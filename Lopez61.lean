/-!
# A counterexample to the exact equality in Conjecture 6.1 of Manuel Lopez

Source, §§1, 5, 6 of the note on Erdős Problem #635
https://github.com/jmanuellb/erdos-635-lean/blob/4d13b854fa881343206737f6724e6ecfdefc695f/note/note.md#L198

This is a complete standalone Lean proof using only the implicit import Init.
Run "lean Lopez61.lean". No other files or downloads are needed.

A finite subset of [1,N] is represented by a list of distinct integers.
An independent subset of F has the extra condition in Extra below.
The conclusion violates the exact equality. It is compatible with a
logarithmic bound for each fixed t.
-/

set_option autoImplicit false

namespace Lopez61

def Admissible (t N : Nat) (S : List Nat) : Prop :=
  S.Nodup ∧ (∀ x ∈ S, 1 ≤ x ∧ x ≤ N) ∧
    ∀ a ∈ S, ∀ b ∈ S, a < b → t ≤ b - a → ¬ (b - a) ∣ b

def Extra (t N : Nat) (J : List Nat) : Prop :=
  Admissible t N J ∧ ∀ x ∈ J, x % 2 = 0 ∧ ∃ k m : Nat, x = 2 ^ k * m ∧ m % 2 = 1 ∧ m < t

def IsMaximum (P : List Nat → Prop) (n : Nat) : Prop :=
  (∃ S, P S ∧ S.length = n) ∧ ∀ S, P S → S.length ≤ n

/-- The integer quotient (N + 1) / 2 equals the ceiling of N/2. -/
def Conjecture61 : Prop :=
  ∀ t N : Nat, 1 ≤ t → 1 ≤ N → ∃ M α : Nat,
    IsMaximum (Admissible t N) M ∧ IsMaximum (Extra t N) α ∧ M = (N + 1) / 2 + α

/-! ## Divisors and primality certificates -/

namespace Cert

def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

private theorem some_factor {ps : List Nat} (hp : ∀ q ∈ ps, Prime q)
    {r : Nat} (hd : r ∣ ps.prod) (hr : r ≠ 1) : ∃ q ∈ ps, q ∣ r := by
  induction ps generalizing r with
  | nil =>
    rw [List.prod_nil] at hd
    exact False.elim (hr (Nat.dvd_one.mp hd))
  | cons p ps ih =>
    rw [List.forall_mem_cons] at hp
    rw [List.prod_cons] at hd
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
    rcases hp.1.2 a ha with rfl | rfl
    · rw [Nat.one_mul] at hr ⊢
      obtain ⟨q, hq, h⟩ := ih hp.2 hb hr
      exact ⟨q, List.mem_cons_of_mem _ hq, h⟩
    · exact ⟨a, List.mem_cons_self, Nat.dvd_mul_right a b⟩

/-- Adding a multiple of a period leaves the residue unchanged. -/
private theorem periodic {a p k : Nat} (hk : a ^ k % p = 1) (i r : Nat) :
    a ^ (i + k * r) % p = a ^ i % p := by
  rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (a ^ k), hk,
    Nat.one_pow, ← Nat.mul_mod, Nat.mul_one]

private theorem least_period {a p n : Nat} (hn : 0 < n) (ht : a ^ n % p = 1) :
    ∃ k : Nat, 0 < k ∧ a ^ k % p = 1 ∧ ∀ m : Nat, a ^ m % p = 1 → k ∣ m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ d : Nat, 0 < d ∧ d < n ∧ a ^ d % p = 1
    · obtain ⟨d, hd, hlt, he⟩ := h
      exact ih d hlt hd he
    refine ⟨n, hn, ht, fun m hm => Nat.dvd_of_mod_eq_zero ?_⟩
    have hz : a ^ (m % n) % p = 1 := by
      rw [← periodic ht (m % n) (m / n), Nat.mod_add_div, hm]
    exact (Nat.eq_zero_or_pos _).resolve_right fun hpos =>
      h ⟨_, hpos, Nat.mod_lt m hn, hz⟩

/-- A period n with a full list of prime-factor tests is minimal. -/
private theorem full_period {a p n : Nat} {ps : List Nat}
    (hp1 : 1 < p) (hn : 0 < n)
    (hf : ps.prod = n) (hp : ∀ q ∈ ps, Prime q)
    (ht : a ^ n % p = 1) (hs : ∀ q ∈ ps, a ^ (n / q) % p ≠ 1)
    {d : Nat} (hd : a ^ d % p = 1) : n ∣ d := by
  obtain ⟨k, _, hk, hm⟩ := least_period hn ht
  obtain ⟨r, hr⟩ := hm n ht
  by_cases hone : r = 1
  · rw [hr, hone, Nat.mul_one]
    exact hm d hd
  have hdiv : r ∣ ps.prod := by rw [hf, hr]; exact Nat.dvd_mul_left r k
  obtain ⟨q, hq, s, hs'⟩ := some_factor hp hdiv hone
  have hqpos : 0 < q := Nat.lt_trans (by decide) (hp q hq).1
  exfalso
  apply hs q hq
  rw [hr, hs', Nat.mul_left_comm k q, Nat.mul_div_cancel_left _ hqpos,
    Nat.pow_mul, Nat.pow_mod, hk, Nat.one_pow, Nat.mod_eq_of_lt hp1]

/-- Lucas's criterion by counting residues. If d is a proper nontrivial
divisor of p, the p - 1 powers of a omit both 0 and d. -/
private theorem lucas {p a : Nat} {ps : List Nat} (hp : 1 < p)
    (hf : ps.prod = p - 1) (hp' : ∀ q ∈ ps, Prime q)
    (ht : a ^ (p - 1) % p = 1) (hs : ∀ q ∈ ps, a ^ ((p - 1) / q) % p ≠ 1) :
    Prime p := by
  let R := (List.range (p - 1)).map fun i => a ^ i % p
  have hp0 : 0 < p := by omega
  have hR : R.Nodup := by
    refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range)
    intro i j _ hj hij he
    have hj' := List.mem_range.mp hj
    change a ^ i % p = a ^ j % p at he
    have hm : a ^ (j - i) % p = 1 := by
      have ee : a ^ (j + (p - 1 - i)) % p = a ^ (i + (p - 1 - i)) % p := by
        rw [Nat.pow_add, Nat.pow_add, Nat.mul_mod, Nat.mul_mod (a ^ i), he]
      rw [show i + (p - 1 - i) = p - 1 by omega, ht,
        show j + (p - 1 - i) = j - i + (p - 1) * 1 by omega, periodic ht] at ee
      exact ee
    have := Nat.le_of_dvd (show 0 < j - i by omega)
      (full_period hp (by omega) hf hp' ht hs hm)
    omega
  refine ⟨hp, fun d hd => ?_⟩
  have hd0 := Nat.pos_of_dvd_of_pos hd hp0
  have hle := Nat.le_of_dvd hp0 hd
  by_cases hd1 : d = 1
  · exact Or.inl hd1
  by_cases hdp : d = p
  · exact Or.inr hdp
  have misses : ∀ x ∈ R, ¬ d ∣ x := by
    intro x hx hx'
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hdi := (Nat.dvd_mod_iff hd).mp hx'
    have hdn := Nat.dvd_trans hdi (Nat.pow_dvd_pow a (Nat.le_of_lt (List.mem_range.mp hi)))
    have h1 := (Nat.dvd_mod_iff hd).mpr hdn
    rw [ht] at h1
    exact hd1 (Nat.dvd_one.mp h1)
  have hu : (0 :: d :: R).Nodup := by
    rw [List.nodup_cons, List.nodup_cons, List.mem_cons]
    exact ⟨fun h => h.elim (by omega) (fun h0 => misses 0 h0 (Nat.dvd_zero d)),
      fun h => misses d h (Nat.dvd_refl d), hR⟩
  have hsub : 0 :: d :: R ⊆ List.range p := by
    intro x hx
    rw [List.mem_range]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact hp0
    · omega
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact Nat.mod_lt _ hp0
  have hcount := hu.length_le_of_subset hsub
  simp only [R, List.length_cons, List.length_map, List.length_range] at hcount
  omega

/-- Binary exponentiation. All certificate tests use kernel reduction. -/
private def powerMod (p a : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | bits + 1, e => (a ^ (e % 2) * (powerMod p a bits (e / 2)) ^ 2) % p

private theorem powerMod_spec (p a bits e : Nat) (hp : 1 < p) (h : e < 2 ^ bits) :
    powerMod p a bits e = a ^ e % p := by
  induction bits generalizing e with
  | zero =>
    rw [Nat.pow_zero] at h
    rw [powerMod, show e = 0 by omega, Nat.pow_zero, Nat.mod_eq_of_lt hp]
  | succ k ih =>
    rw [Nat.pow_succ] at h
    have hhalf : e / 2 < 2 ^ k := by omega
    rw [powerMod, ih _ hhalf, Nat.mul_mod, ← Nat.pow_mod,
      ← Nat.mul_mod, ← Nat.pow_mul, ← Nat.pow_add, Nat.mul_comm (e / 2), Nat.mod_add_div]

private theorem certify (p a : Nat) (ps : List Nat)
    (hp : 1 < p) (hsize : p < 2 ^ 64)
    (hf : ps.prod = p - 1) (hpr : ∀ q ∈ ps, Prime q)
    (ht : powerMod p a 64 (p - 1) = 1)
    (hs : ∀ q ∈ ps, powerMod p a 64 ((p - 1) / q) ≠ 1) : Prime p := by
  have h : p - 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hsize
  rw [powerMod_spec _ _ _ _ hp h] at ht
  refine lucas hp hf hpr ht fun q hq => ?_
  rw [← powerMod_spec _ _ _ _ hp (Nat.lt_of_le_of_lt (Nat.div_le_self _ q) h)]
  exact hs q hq

private theorem small (p : Nat) (hp : 1 < p)
    (h : (List.range p).all (fun d => decide (d ∣ p → d = 1)) = true) : Prime p := by
  refine ⟨hp, fun d hd => ?_⟩
  have hle := Nat.le_of_dvd (show 0 < p by omega) hd
  by_cases heq : d = p
  · exact Or.inr heq
  have hm := List.all_eq_true.mp h d (List.mem_range.mpr (by omega))
  exact Or.inl (of_decide_eq_true hm hd)

theorem prime2 : Prime 2 :=
  small _ (by decide) (by decide +kernel)

theorem prime3 : Prime 3 :=
  small _ (by decide) (by decide +kernel)

theorem prime5 : Prime 5 :=
  small _ (by decide) (by decide +kernel)

theorem prime7 : Prime 7 :=
  small _ (by decide) (by decide +kernel)

theorem prime11 : Prime 11 :=
  small _ (by decide) (by decide +kernel)

theorem prime13 : Prime 13 :=
  small _ (by decide) (by decide +kernel)

theorem prime17 : Prime 17 :=
  small _ (by decide) (by decide +kernel)

theorem prime23 : Prime 23 :=
  small _ (by decide) (by decide +kernel)

theorem prime29 : Prime 29 :=
  small _ (by decide) (by decide +kernel)

theorem prime31 : Prime 31 :=
  small _ (by decide) (by decide +kernel)

theorem prime37 : Prime 37 :=
  small _ (by decide) (by decide +kernel)

theorem prime41 : Prime 41 :=
  small _ (by decide) (by decide +kernel)

theorem prime61 : Prime 61 :=
  small _ (by decide) (by decide +kernel)

theorem prime67 : Prime 67 :=
  small _ (by decide) (by decide +kernel)

theorem prime79 : Prime 79 :=
  small _ (by decide) (by decide +kernel)

theorem prime89 : Prime 89 :=
  small _ (by decide) (by decide +kernel)

theorem prime151 : Prime 151 := by
  refine certify _ 6 [2, 3, 5, 5]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime2, prime3, prime5]

theorem prime223 : Prime 223 := by
  refine certify _ 3 [2, 3, 37]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime2, prime3, prime37]

theorem prime331 : Prime 331 := by
  refine certify _ 3 [2, 3, 5, 11]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime2, prime3, prime5, prime11]

theorem prime991 : Prime 991 := by
  refine certify _ 6 [2, 3, 3, 5, 11]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime2, prime3, prime5, prime11]

theorem prime1321 : Prime 1321 := by
  refine certify _ 13 [2, 2, 2, 3, 5, 11]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime2, prime3, prime5, prime11]

theorem prime1423 : Prime 1423 := by
  refine certify _ 3 [2, 3, 3, 79]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime2, prime3, prime79]

theorem prime2551 : Prime 2551 := by
  refine certify _ 6 [2, 3, 5, 5, 17]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime2, prime3, prime5, prime17]

theorem prime2677 : Prime 2677 := by
  refine certify _ 2 [2, 2, 3, 223]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime2, prime3, prime223]

theorem prime8539 : Prime 8539 := by
  refine certify _ 2 [2, 3, 1423]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime2, prime3, prime1423]

theorem prime1058389 : Prime 1058389 := by
  refine certify _ 2 [2, 2, 3, 89, 991]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime2, prime3, prime89, prime991]

theorem prime7327657 : Prime 7327657 := by
  refine certify _ 19 [2, 2, 2, 3, 3, 7, 7, 31, 67]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime2, prime3, prime7, prime31, prime67]

theorem prime193707721 : Prime 193707721 := by
  refine certify _ 59 [2, 2, 2, 3, 3, 3, 5, 67, 2677]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime2, prime3, prime5, prime67, prime2677]

theorem prime715827883 : Prime 715827883 := by
  refine certify _ 5 [2, 3, 7, 11, 31, 151, 331]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime2, prime3, prime7, prime11, prime31, prime151, prime331]

theorem prime2147483647 : Prime 2147483647 := by
  refine certify _ 7 [2, 3, 3, 7, 11, 31, 151, 331]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime2, prime3, prime7, prime11, prime31, prime151, prime331]

theorem prime2385608807 : Prime 2385608807 := by
  refine certify _ 5 [2, 7, 7, 23, 1058389]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime2, prime7, prime23, prime1058389]

theorem prime761838257287 : Prime 761838257287 := by
  refine certify _ 3 [2, 3, 3, 29, 67, 2551, 8539]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime2, prime3, prime29, prime67, prime2551, prime8539]

theorem prime6713103182899 : Prime 6713103182899 := by
  refine certify _ 19 [2, 3, 7, 67, 2385608807]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime2, prime3, prime7, prime67, prime2385608807]

theorem prime2305843009213693951 : Prime 2305843009213693951 := by
  refine certify _ 37 [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime2, prime3, prime5, prime7, prime11, prime13, prime31, prime41, prime61, prime151, prime331, prime1321]

/-- A divisor of a product of primes is a subproduct of the list. -/
def subproducts : List Nat → List Nat
  | [] => [1]
  | p :: ps =>
    let D := subproducts ps
    D ++ D.map (p * ·)

theorem mem_subproducts {ps : List Nat} (hp : ∀ p ∈ ps, Prime p)
    {d : Nat} (hd : d ∣ ps.prod) : d ∈ subproducts ps := by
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
    rcases hp.1.2 r hr with rfl | rfl
    · exact Or.inl (by simpa using hmem)
    · exact Or.inr (List.mem_map.mpr ⟨s, hmem, rfl⟩)

theorem dvdpow {k d : Nat} (hd : d ∣ 2 ^ k) :
    ∃ i : Nat, i ≤ k ∧ 2 ^ i = d := by
  induction k generalizing d with
  | zero =>
    rw [Nat.pow_zero] at hd
    exact ⟨0, Nat.le_refl _, (Nat.dvd_one.mp hd).symm⟩
  | succ k ih =>
    rw [Nat.pow_succ] at hd
    obtain ⟨r, s, hr, hs, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨i, hi, rfl⟩ := ih hr
    rcases prime2.2 s hs with h | h
    · exact ⟨i, by omega, by rw [h, Nat.mul_one]⟩
    · exact ⟨i + 1, by omega, by rw [h, Nat.pow_succ]⟩

end Cert

/-! ## Properties of admissible sets -/

/-- A forbidden pair, seen from either endpoint. -/
def Step (t x y : Nat) : Prop :=
  ∃ d : Nat, t ≤ d ∧ d ∣ x ∧ (y = x + d ∨ x = y + d)

theorem Step.other {t x y : Nat} (h : Step t x y) : Step t y x := by
  obtain ⟨d, ht, hd, hxy⟩ := h
  refine ⟨d, ht, ?_, hxy.symm⟩
  rcases hxy with h | h
  · rw [h]
    exact Nat.dvd_add hd (Nat.dvd_refl _)
  · rw [show y = x - d by omega]
    exact Nat.dvd_sub hd (Nat.dvd_refl _)

theorem toStep {t a b : Nat} (hlt : a < b) (h : t ≤ b - a) (hd : b - a ∣ b) :
    Step t b a :=
  ⟨b - a, h, hd, Or.inr (by omega)⟩

theorem Admissible.append {t N : Nat} {S T : List Nat}
    (ha : Admissible t N S) (hb : Admissible t N T)
    (hne : ∀ x ∈ S, ∀ y ∈ T, x ≠ y)
    (h : ∀ x ∈ S, ∀ y ∈ T, ¬ Step t x y) : Admissible t N (S ++ T) := by
  refine ⟨List.nodup_append.mpr ⟨ha.1, hb.1, hne⟩, ?_, ?_⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (ha.2.1 x) (hb.2.1 x)
  intro x hx y hy hl ht hd
  rcases List.mem_append.mp hx with hx | hx <;> rcases List.mem_append.mp hy with hy | hy
  · exact ha.2.2 x hx y hy hl ht hd
  · exact h x hx y hy (toStep hl ht hd).other
  · exact h y hy x hx (toStep hl ht hd)
  · exact hb.2.2 x hx y hy hl ht hd

/-- Existence of an odd divisor at least t. -/
def Large (t x : Nat) : Prop := ∃ d, d % 2 = 1 ∧ d ∣ x ∧ t ≤ d

theorem Large.excludes {t N x : Nat} {J : List Nat} (h : Large t x) (hj : Extra t N J) :
    x ∉ J := by
  intro hx
  obtain ⟨d, hodd, hd, ht⟩ := h
  obtain ⟨_, k, m, hm, hm1, hm2⟩ := hj.2 x hx
  rw [hm] at hd
  have hc : d.Coprime 2 := by
    rcases Cert.prime2.2 _ (Nat.gcd_dvd_right d 2) with h | h
    · exact h
    have hg := Nat.gcd_dvd_left d 2
    rw [h, Nat.dvd_iff_mod_eq_zero, hodd] at hg
    contradiction
  have := Nat.le_of_dvd (show 0 < m by omega) ((hc.pow_right k).dvd_of_dvd_mul_left hd)
  omega

theorem Step.fromOdd {t x y : Nat} (h : Step t x y) (hx : x % 2 = 1) :
    y % 2 = 0 ∧ Large t y := by
  obtain ⟨d, ht, hd, hxy⟩ := h
  have hodd : d % 2 = 1 := by
    have hn : ¬ 2 ∣ d := fun h => by
      have := Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h hd)
      omega
    omega
  refine ⟨by omega, d, hodd, ?_, ht⟩
  rcases hxy with h | h
  · rw [h]
    exact Nat.dvd_add hd (Nat.dvd_refl _)
  · rw [show y = x - d by omega]
    exact Nat.dvd_sub hd (Nat.dvd_refl _)

/-! ## Verification of all possible neighbours -/

namespace Cert

/-- A convenient candidate for a large odd divisor. Its parity is checked. -/
def part (y : Nat) : Nat := y / y.gcd (2 ^ 256)

def largeOK (t y : Nat) : Bool := decide (part y % 2 = 1 ∧ t ≤ part y)

theorem large_spec {t y : Nat} (h : largeOK t y = true) : Large t y :=
  ⟨part y, (of_decide_eq_true h).1, Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _),
    (of_decide_eq_true h).2⟩

def endpointOK (t N lo hi y : Nat) : Bool :=
  decide (1 ≤ y → y ≤ N →
    (y % 2 = 1 → y = lo ∨ y = hi) ∧ (y % 2 = 0 → largeOK t y = true))

def stepsOK (t N lo hi x k : Nat) (ps : List Nat) : Bool :=
  (List.range (k + 1)).all fun i =>
    (subproducts ps).all fun s =>
      let d := 2 ^ i * s
      decide (d < t) || (endpointOK t N lo hi (x - d) && endpointOK t N lo hi (x + d))

def Good (t N lo hi x : Nat) : Prop :=
  ∀ y, 1 ≤ y → y ≤ N → Step t x y →
    (y % 2 = 1 → y = lo ∨ y = hi) ∧ (y % 2 = 0 → Large t y)

theorem stepsOK_spec {t N lo hi x k : Nat} {ps : List Nat}
    (hp : ∀ p ∈ ps, Prime p) (hx : x = 2 ^ k * ps.prod)
    (hc : stepsOK t N lo hi x k ps = true) : Good t N lo hi x := by
  intro y h1 hN e
  obtain ⟨d, ht, hd, hxy⟩ := e
  rw [hx] at hd
  obtain ⟨r, s, hr, hs, rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨i, hi', rfl⟩ := dvdpow hr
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
  have hend := of_decide_eq_true hyok h1 hN
  exact ⟨hend.1, fun hy => large_spec (hend.2 hy)⟩

end Cert

/-! ## Replacing two odd vertices by three even ones -/

def odds (N : Nat) : List Nat := (List.range ((N + 1) / 2)).map fun i => 2 * i + 1

theorem odds_nodup (N : Nat) : (odds N).Nodup := by
  refine List.pairwise_map.mpr (List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range)
  intro i j _ _ hij he
  change 2 * i + 1 = 2 * j + 1 at he
  omega

theorem erase_bound (S : List Nat) (x : Nat) : S.length ≤ (S.erase x).length + 1 := by
  rw [List.length_erase]
  split <;> omega

/-- An explicit enlargement works for every admissible J in F. -/
theorem enlarge {t N lo hi : Nat} {X J : List Nat}
    (hJ : Extra t N J) (hX : Admissible t N X) (hsize : X.length = 3)
    (hlarge : ∀ x ∈ X, x % 2 = 0 ∧ Large t x)
    (hgood : ∀ x ∈ X, Cert.Good t N lo hi x) :
    ∃ S, Admissible t N S ∧ (N + 1) / 2 + J.length < S.length := by
  let O := ((odds N).erase lo).erase hi
  have ho := odds_nodup N
  have ho' := List.Nodup.erase lo ho
  have oInfo : ∀ o ∈ O, (1 ≤ o ∧ o ≤ N) ∧ o % 2 = 1 ∧ ¬ (o = lo ∨ o = hi) := by
    intro o h
    have hoo := List.mem_of_mem_erase h
    have hne : ¬ (o = lo ∨ o = hi) := by
      rintro (rfl | rfl)
      · exact ho.not_mem_erase hoo
      · exact ho'.not_mem_erase h
    obtain ⟨i, hi', rfl⟩ := List.mem_map.mp (List.mem_of_mem_erase hoo)
    have := List.mem_range.mp hi'
    exact ⟨by omega, by omega, hne⟩
  have hO : Admissible t N O := by
    refine ⟨List.Nodup.erase hi ho', fun x hx => (oInfo x hx).1, ?_⟩
    intro a ha b hb hl ht hd
    have := ((toStep hl ht hd).fromOdd (oInfo b hb).2.1).1
    have := (oInfo a ha).2.1
    omega
  have hOJ : Admissible t N (O ++ J) := by
    refine hO.append hJ.1 ?_ ?_
    · intro x hx y hy he
      have := (oInfo x hx).2.1
      have := (hJ.2 y hy).1
      omega
    intro x hx y hy h
    exact (h.fromOdd (oInfo x hx).2.1).2.excludes hJ hy
  have hall : Admissible t N (X ++ (O ++ J)) := by
    refine hX.append hOJ ?_ ?_
    · intro x hx y hy he
      subst y
      rcases List.mem_append.mp hy with h | h
      · have := (oInfo x h).2.1
        have := (hlarge x hx).1
        omega
      · exact (hlarge x hx).2.excludes hJ h
    intro x hx y hy h
    obtain ⟨h1, hN⟩ := hOJ.2.1 y hy
    have hg := hgood x hx y h1 hN h
    rcases List.mem_append.mp hy with hy | hy
    · exact (oInfo y hy).2.2 (hg.1 (oInfo y hy).2.1)
    · exact (hg.2 (hJ.2 y hy).1).excludes hJ hy
  refine ⟨_, hall, ?_⟩
  have h₁ := erase_bound (odds N) lo
  have h₂ := erase_bound ((odds N).erase lo) hi
  have hlen : (odds N).length = (N + 1) / 2 := by simp [odds]
  rw [List.length_append, List.length_append]
  unfold O
  omega

/-! ## The numerical certificates -/

namespace Witness
open Cert

def A : Nat := 2 ^ 61
def B : Nat := 2 ^ 67
def C : Nat := 2 ^ 62

def u : Nat := (B - 1) * ((C - 1) / 3)
def v : Nat := (A - 1) * ((C - 1) / 3)
def w : Nat := (A - 1) * ((B + 1) / 3)

def x₁ : Nat := A * u
def x₂ : Nat := B * v
def x₃ : Nat := C * w

def lo : Nat := (B - 1) * v
def hi : Nat := (B + 1) * v

def X : List Nat := [x₁, x₂, x₃]
def T : Nat := 10 ^ 32
def N : Nat := x₁

theorem first : Good T N lo hi x₁ := by
  refine stepsOK_spec (ps := [193707721, 761838257287, 2147483647, 715827883])
    (k := 61) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime193707721, prime761838257287, prime2147483647, prime715827883]

theorem middle : Good T N lo hi x₂ := by
  refine stepsOK_spec (ps := [2147483647, 715827883, 2305843009213693951])
    (k := 67) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime2147483647, prime715827883, prime2305843009213693951]

theorem last : Good T N lo hi x₃ := by
  refine stepsOK_spec (ps := [7327657, 6713103182899, 2305843009213693951])
    (k := 62) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime7327657, prime6713103182899, prime2305843009213693951]

theorem triple : Admissible T N X := by
  unfold Admissible X
  decide +kernel

theorem even_large : ∀ x ∈ X, x % 2 = 0 ∧ Large T x := by
  intro x hx
  refine ⟨?_, large_spec ?_⟩
  all_goals
    simp [X] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel

theorem good : ∀ x ∈ X, Good T N lo hi x := by
  simp [X, first, middle, last]

end Witness
open Witness

/-- Strict improvement for every choice of extra even vertices. -/
theorem counterexample :
    let t : Nat := 10 ^ 32
    let n : Nat := 523091811282223396869343721638232937860429880070403784704
    ∀ J, Extra t n J → ∃ S, Admissible t n S ∧ (n + 1) / 2 + J.length < S.length :=
  fun _ hj => enlarge hj triple rfl even_large good

private theorem boundedMaximum {P : List Nat → Prop} (he : P []) (k : Nat)
    (hb : ∀ S, P S → S.length ≤ k) : ∃ m, IsMaximum P m := by
  induction k with
  | zero => exact ⟨0, ⟨[], he, rfl⟩, hb⟩
  | succ k ih =>
    by_cases h : ∃ S, P S ∧ S.length = k + 1
    · exact ⟨k + 1, h, hb⟩
    refine ih fun S hs => ?_
    have hne : S.length ≠ k + 1 := fun hh => h ⟨S, hs, hh⟩
    have := hb S hs
    omega

/-- Both maxima exist. For a duplicate-free list contained in [1,N],
even the loose bound N + 1 suffices to ensure attainment. -/
theorem maxima (t n : Nat) :
    (∃ m, IsMaximum (Admissible t n) m) ∧ (∃ α, IsMaximum (Extra t n) α) := by
  have hb : ∀ S, Admissible t n S → S.length ≤ n + 1 := by
    intro S hs
    have hsub : S ⊆ List.range (n + 1) := fun x hx =>
      List.mem_range.mpr (Nat.lt_succ_of_le (hs.2.1 x hx).2)
    simpa using hs.1.length_le_of_subset hsub
  exact ⟨boundedMaximum (by simp [Admissible]) _ hb,
    boundedMaximum (by simp [Extra, Admissible]) (n + 1) fun S hs => hb S hs.1⟩

/-- A statement involving only lists, arithmetic and divisibility. The
same admissible S beats the proposed value for every eligible J. -/
theorem direct_counterexample :
    let t : Nat := 10 ^ 32
    let n : Nat := 523091811282223396869343721638232937860429880070403784704
    ∃ S : List Nat, S.Nodup ∧ (∀ x ∈ S, 1 ≤ x ∧ x ≤ n) ∧
      (∀ a ∈ S, ∀ b ∈ S, a < b → t ≤ b - a → ¬ (b - a) ∣ b) ∧
      ∀ J : List Nat, J.Nodup → (∀ x ∈ J, 1 ≤ x ∧ x ≤ n) →
        (∀ a ∈ J, ∀ b ∈ J, a < b → t ≤ b - a → ¬ (b - a) ∣ b) →
        (∀ x ∈ J, x % 2 = 0 ∧ ∃ k m : Nat, x = 2 ^ k * m ∧ m % 2 = 1 ∧ m < t) →
        (n + 1) / 2 + J.length < S.length := by
  obtain ⟨α, ⟨J, hJ, hlen⟩, hmax⟩ := (maxima T N).2
  obtain ⟨S, hS, hlt⟩ := counterexample J hJ
  refine ⟨S, hS.1, hS.2.1, hS.2.2, ?_⟩
  intro K hnd hb had hx
  have hle := hmax K ⟨⟨hnd, hb, had⟩, hx⟩
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans hle (Nat.le_of_eq hlen.symm)) _) hlt

theorem not_conjecture61 : ¬ Conjecture61 := by
  intro h
  obtain ⟨m, α, hm, hα, he⟩ := h T N (by decide) (by decide)
  obtain ⟨J, hJ, hlen⟩ := hα.1
  obtain ⟨S, hS, hlt⟩ := counterexample J hJ
  have hle := hm.2 S hS
  change (N + 1) / 2 + J.length < S.length at hlt
  omega

end Lopez61

#check Lopez61.counterexample
#check Lopez61.direct_counterexample
#check Lopez61.not_conjecture61

/-- info: 'Lopez61.not_conjecture61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lopez61.not_conjecture61

/-- info: 'Lopez61.direct_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lopez61.direct_counterexample

#print axioms Lopez61.counterexample
#print axioms Lopez61.direct_counterexample
#print axioms Lopez61.not_conjecture61
