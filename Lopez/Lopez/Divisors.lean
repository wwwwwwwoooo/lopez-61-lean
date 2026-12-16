import Lopez.Basic

/-!
# A certificate for every neighbour of a vertex

For `x = 2^k * factors.prod`, every possible difference is a power of two
times a subproduct of `factors`. Each prime factor is supplied with its proof.
For both signs we test the relevant odd endpoints and a lower bound on the
odd part of each even endpoint.
-/

namespace Lopez.Certificate

/-- Subproducts of a list, including the empty product. -/
def subproducts : List ℕ → List ℕ
  | [] => [1]
  | p :: ps =>
    let D := subproducts ps
    D ++ D.map (p * ·)

theorem mem_subproducts {ps : List ℕ} (hp : ∀ p ∈ ps, Nat.Prime p)
    {d : ℕ} (hd : d ∣ ps.prod) : d ∈ subproducts ps := by
  induction ps generalizing d with
  | nil =>
    simp only [List.prod_nil, Nat.dvd_one] at hd
    simp [subproducts, hd]
  | cons p ps ih =>
    rw [List.forall_mem_cons] at hp
    rw [List.prod_cons] at hd
    obtain ⟨r, s, hr, hs, rfl⟩ := Nat.dvd_mul.mp hd
    have hmem := ih hp.2 hs
    rw [subproducts, List.mem_append]
    rcases (Nat.dvd_prime hp.1).mp hr with rfl | rfl
    · exact Or.inl (by simpa using hmem)
    · exact Or.inr (List.mem_map.mpr ⟨s, hmem, rfl⟩)

/-- Extract an odd divisor using a bounded power of two. The fallback to zero
preserves the lower bound even for an input divisible by 2^257. -/
def lowerOdd (y : ℕ) : ℕ :=
  let q := y / y.gcd (2 ^ 256)
  if q % 2 = 1 then q else 0

theorem lowerOdd_le (y : ℕ) (hy : 0 < y) : lowerOdd y ≤ oddPart y := by
  unfold lowerOdd
  dsimp only
  split
  · next h =>
    have hd := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left y (2 ^ 256))
    exact Nat.le_of_dvd (Nat.ordCompl_pos 2 hy.ne')
      (Nat.dvd_ordCompl_of_dvd_not_dvd hd (by omega))
  · exact Nat.zero_le _

/-- A neighbour in the interval is either one of the two allowed odds,
or an even whose odd part is at least the threshold. -/
def endpointOK (t N lo hi y : ℕ) : Bool :=
  decide (1 ≤ y → y ≤ N →
    (y % 2 = 1 → y = lo ∨ y = hi) ∧ (y % 2 = 0 → t ≤ lowerOdd y))

def stepsOK (t N lo hi x k : ℕ) (ps : List ℕ) : Bool :=
  (List.range (k + 1)).all fun i =>
    (subproducts ps).all fun s =>
      let d := 2 ^ i * s
      decide (d < t) || (endpointOK t N lo hi (x - d) && endpointOK t N lo hi (x + d))

theorem stepsOK_spec {t N lo hi x k : ℕ} {ps : List ℕ}
    (hp : ∀ p ∈ ps, Nat.Prime p) (hx : x = 2 ^ k * ps.prod)
    (hc : stepsOK t N lo hi x k ps = true) :
    ∀ y ∈ Finset.Icc 1 N, Edge t x y →
      (Odd y → y ∈ ({lo, hi} : Finset ℕ)) ∧ (Even y → t ≤ oddPart y) := by
  intro y hy e
  obtain ⟨d, _, ht, hd, hxy⟩ := e.step
  rw [hx] at hd
  obtain ⟨r, s, hr, hs, rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨i, hi', rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hr
  have h := List.all_eq_true.mp (List.all_eq_true.mp hc i
    (List.mem_range.mpr (Nat.lt_succ_of_le hi'))) s (mem_subproducts hp hs)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have hboth := h.resolve_left (Nat.not_lt.mpr ht)
  have hyok : endpointOK t N lo hi y = true := by
    rcases hxy with hxy | hxy
    · rw [hxy]
      exact hboth.2
    · rw [show y = x - 2 ^ i * s by omega]
      exact hboth.1
  obtain ⟨h1, hN⟩ := Finset.mem_Icc.mp hy
  have hend := of_decide_eq_true hyok h1 hN
  simp only [Nat.odd_iff, Nat.even_iff, Finset.mem_insert, Finset.mem_singleton]
  exact ⟨hend.1, fun hEven => (hend.2 hEven).trans (lowerOdd_le y h1)⟩

end Lopez.Certificate
