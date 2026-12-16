import Lopez.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Ring

/-!
# Putting arbitrarily many copies of an exchange in one interval

Use multipliers s in (W N, W (N+1)] congruent to 1 modulo (N+1)!.
Intervals occupied by the multiples of any two distinct original vertices
are disjoint. Every forbidden neighbour of s x at threshold W N t is itself
a multiple of s, since the quotient of s x by the difference is at most N+1.
-/

namespace Lopez

open Finset

/-- Conditions on one multiplier. -/
structure Scale (N W s : ℕ) : Prop where
  lower : W * N < s
  upper : s ≤ W * (N + 1)
  coprime : ∀ r, 0 < r → r ≤ N + 1 → s.Coprime r

namespace Scale
variable {N W s r x y t : ℕ}

theorem pos (hs : Scale N W s) : 0 < s := lt_of_le_of_lt (Nat.zero_le _) hs.lower

theorem odd (hs : Scale N W s) (hN : 1 ≤ N) : Odd s :=
  Nat.coprime_two_right.mp (hs.coprime 2 (by decide) (by omega))

theorem bounded (hs : Scale N W s) (hx : x ∈ Icc 1 N) :
    s * x ∈ Icc 1 (W * N * (N + 1)) := by
  obtain ⟨hx1, hxN⟩ := mem_Icc.mp hx
  refine mem_Icc.mpr ⟨Nat.mul_pos hs.pos hx1, ?_⟩
  calc
    s * x ≤ W * (N + 1) * N := Nat.mul_le_mul hs.upper hxN
    _ = W * N * (N + 1) := by ring

/-- The interval of multipliers is narrow enough to preserve the order
between *different* original vertices, even with different multipliers. -/
theorem separate (hs : Scale N W s) (hx : x ≤ N) (hxy : x < y) :
    s * x ≤ W * N * y := by
  calc
    s * x ≤ W * (N + 1) * x := Nat.mul_le_mul_right _ hs.upper
    _ = W * N * x + W * x := by ring
    _ ≤ W * N * x + W * N := Nat.add_le_add_left (Nat.mul_le_mul_left W hx) _
    _ = W * N * (x + 1) := (Nat.mul_succ _ _).symm
    _ ≤ W * N * y := Nat.mul_le_mul_left _ hxy

theorem unique (hs : Scale N W s) (hr : Scale N W r)
    (hx : x ∈ Icc 1 N) (hy : y ∈ Icc 1 N) (he : s * x = r * y) :
    s = r ∧ x = y := by
  obtain ⟨hx1, hxN⟩ := mem_Icc.mp hx
  obtain ⟨hy1, hyN⟩ := mem_Icc.mp hy
  rcases lt_trichotomy x y with h | h | h
  · exact False.elim ((hs.separate hxN h).not_gt
      ((Nat.mul_lt_mul_of_pos_right hr.lower hy1).trans_eq he.symm))
  · subst y
    exact ⟨Nat.eq_of_mul_eq_mul_right hx1 he, rfl⟩
  · exact False.elim ((hr.separate hyN h).not_gt
      ((Nat.mul_lt_mul_of_pos_right hs.lower hx1).trans_eq he))

/-- With the scaled threshold, large odd parts stay large. -/
theorem large (hs : Scale N W s) (hN : 1 ≤ N) (hx : t ≤ oddPart x) :
    s * t ≤ oddPart (s * x) := by
  have hodd : ¬2 ∣ s := fun h =>
    Nat.not_even_iff_odd.mpr (hs.odd hN) (even_iff_two_dvd.mpr h)
  unfold oddPart at *
  rw [Nat.ordCompl_mul, (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr
    (Or.inr hodd)]
  exact Nat.mul_le_mul_left s hx

/-- All neighbours of a scaled vertex lift from the original interval.
The bound on `r` makes it coprime to `s`, forcing the difference to contain
the whole factor `s`. -/
theorem pull_edge (hs : Scale N W s) (ht : 1 ≤ t) (htN : t ≤ N)
    (hx : x ∈ Icc 1 N) (hy : y ∈ Icc 1 (W * N * (N + 1)))
    (edge : Edge (W * N * t) (s * x) y) :
    ∃ z ∈ Icc 1 N, y = s * z ∧ Edge t x z := by
  obtain ⟨d, hdp, hdt, hd, hxy⟩ := edge.step
  have hx' := mem_Icc.mp (hs.bounded hx)
  have hy' := mem_Icc.mp hy
  obtain ⟨r, hr⟩ := hd
  have hrp : 0 < r := Nat.pos_of_mul_pos_left (hr ▸ hx'.1 : 0 < d * r)
  have hbase : W * N ≤ d := by
    exact (Nat.le_mul_of_pos_right _ ht).trans hdt
  have hrN : r ≤ N + 1 := by
    apply Nat.le_of_mul_le_mul_left _ hdp
    exact hr ▸ (hx'.2.trans (Nat.mul_le_mul_right (N + 1) hbase))
  have hsd : s ∣ d := (hs.coprime r hrp hrN).dvd_of_dvd_mul_right
    (hr ▸ dvd_mul_right s x)
  obtain ⟨d', rfl⟩ := hsd
  have hd'p : 0 < d' := Nat.pos_of_mul_pos_left hdp
  have hd't : t ≤ d' := by
    by_contra! hlt
    have hgap : s * d' < W * N * t := by
      calc
        s * d' ≤ W * (N + 1) * d' := Nat.mul_le_mul_right _ hs.upper
        _ = W * N * d' + W * d' := by ring
        _ < W * N * d' + W * N := Nat.add_lt_add_left
          (Nat.mul_lt_mul_of_pos_left (hlt.trans_le htN)
            (Nat.pos_of_mul_pos_right (hs.pos.trans_le hs.upper))) _
        _ = W * N * (d' + 1) := (Nat.mul_succ _ _).symm
        _ ≤ W * N * t := Nat.mul_le_mul_left _ hlt
    exact hgap.not_ge hdt
  have hdiv : d' ∣ x := Nat.dvd_of_mul_dvd_mul_left hs.pos ⟨r, hr⟩
  have hsy : s ∣ y := by
    rcases hxy with h | h
    · rw [h]
      exact Nat.dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
    · rw [show y = s*x - s*d' by omega]
      exact Nat.dvd_sub (dvd_mul_right _ _) (dvd_mul_right _ _)
  obtain ⟨z, rfl⟩ := hsy
  have hz1 : 0 < z := Nat.pos_of_mul_pos_left hy'.1
  have hzN : z ≤ N := by
    have h := (Nat.mul_lt_mul_of_pos_right hs.lower hz1).trans_le hy'.2
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left h)
  refine ⟨z, mem_Icc.mpr ⟨hz1, hzN⟩, rfl, edge_of_step hd'p hd't hdiv ?_⟩
  rcases hxy with h | h
  · exact Or.inl (Nat.mul_left_cancel hs.pos (h.trans (Nat.mul_add _ _ _).symm))
  · exact Or.inr (Nat.mul_left_cancel hs.pos (h.trans (Nat.mul_add _ _ _).symm))

end Scale

/-- The union of the copies of U rescaled by all the multipliers in R. -/
def copies (R U : Finset ℕ) : Finset ℕ :=
  (R ×ˢ U).image fun p => p.1 * p.2

theorem mem_copies {R U : Finset ℕ} {v : ℕ} :
    v ∈ copies R U ↔ ∃ s ∈ R, ∃ x ∈ U, v = s * x := by
  simp only [copies, mem_image, Prod.exists, mem_product]
  constructor
  · rintro ⟨s, x, ⟨hs, hx⟩, h⟩
    exact ⟨s, hs, x, hx, h.symm⟩
  · rintro ⟨s, hs, x, hx, h⟩
    exact ⟨s, x, ⟨hs, hx⟩, h.symm⟩

theorem card_copies {N W : ℕ} {R X : Finset ℕ} (hR : ∀ s ∈ R, Scale N W s)
    (hX : X ⊆ Icc 1 N) : (copies R X).card = R.card * X.card := by
  rw [copies, ← card_product, card_image_iff]
  rintro ⟨s, x⟩ hs ⟨r, y⟩ hr he
  obtain ⟨hs, hx⟩ := mem_product.mp hs
  obtain ⟨hr, hy⟩ := mem_product.mp hr
  obtain ⟨h₁, h₂⟩ := (hR s hs).unique (hR r hr) (hX hx) (hX hy) he
  exact Prod.ext h₁ h₂

/-- The threshold may increase and the interval may shrink as long as all
selected copies still fit, with their large odd parts above the new threshold. -/
theorem Exchange.copies {t N W U V : ℕ} {R X Z : Finset ℕ}
    (e : Exchange t N X Z) (ht : 1 ≤ t) (htN : t ≤ N)
    (hR : ∀ s ∈ R, Scale N W s) :
    W * N * t ≤ U → V ≤ W * N * (N + 1) →
    (∀ s ∈ R, U ≤ s * t ∧ s * N ≤ V) →
    Exchange U V (copies R X) (copies R Z) := by
  intro hU hV hfit
  have weaken : ∀ {x y}, Edge U x y → Edge (W * N * t) x y := by
    rintro x y (⟨h, h', hd⟩ | ⟨h, h', hd⟩)
    · exact .inl ⟨h, hU.trans h', hd⟩
    · exact .inr ⟨h, hU.trans h', hd⟩
  have hn := ht.trans htN
  constructor
  · intro v hv
    obtain ⟨s, hs, x, hx, rfl⟩ := mem_copies.mp hv
    have hx' := mem_Icc.mp (e.bounded hx)
    exact mem_Icc.mpr ⟨Nat.mul_pos (hR s hs).pos hx'.1,
      (Nat.mul_le_mul_left s hx'.2).trans (hfit s hs).2⟩
  · refine admissible_iff.mpr fun v hv u hu h => ?_
    obtain ⟨s, hs, x, hx, rfl⟩ := mem_copies.mp hv
    obtain ⟨r, hr, y, hy, rfl⟩ := mem_copies.mp hu
    obtain ⟨z, hz, he, hedge⟩ := (hR s hs).pull_edge ht htN (e.bounded hx)
      ((hR r hr).bounded (e.bounded hy)) (weaken h)
    have hyz := ((hR r hr).unique (hR s hs) (e.bounded hy) hz he).2
    exact admissible_iff.mp e.admissible x hx z (hyz ▸ hy) hedge
  · intro v hv
    obtain ⟨s, _, x, hx, rfl⟩ := mem_copies.mp hv
    exact (e.even x hx).mul_left _
  · intro v hv
    obtain ⟨s, hs, x, hx, rfl⟩ := mem_copies.mp hv
    exact (hfit s hs).1.trans ((hR s hs).large hn (e.large x hx))
  · intro v hv y hy h
    obtain ⟨s, hs, x, hx, rfl⟩ := mem_copies.mp hv
    have hy' := mem_Icc.mp hy
    obtain ⟨z, hz, rfl, hedge⟩ := (hR s hs).pull_edge ht htN (e.bounded hx)
      (mem_Icc.mpr ⟨hy'.1, hy'.2.trans hV⟩) (weaken h)
    obtain ⟨ho, he⟩ := e.neighbours x hx z hz hedge
    constructor
    · intro hodd
      have hzodd := Nat.not_even_iff_odd.mp fun hzeven =>
        Nat.not_even_iff_odd.mpr hodd (hzeven.mul_left s)
      exact mem_copies.mpr ⟨s, hs, z, ho hzodd, rfl⟩
    · intro heven
      have hzeven := Nat.not_odd_iff_even.mp fun hzodd =>
        Nat.not_even_iff_odd.mpr (((hR s hs).odd hn).mul hzodd) heven
      exact (hfit s hs).1.trans ((hR s hs).large hn (he hzeven))

/-- Choose k multipliers in the middle third of the admissible interval. -/
theorem scales_exist (k N : ℕ) :
    let D := (N + 1).factorial
    ∃ R : Finset ℕ, R.card = k ∧ ∀ s ∈ R,
      Scale N (3 * k * D) s ∧ k * D * (3 * N + 1) ≤ s ∧ s ≤ k * D * (3 * N + 2) := by
  intro D
  have hD : 0 < D := Nat.factorial_pos _
  let f := fun i : ℕ => 1 + D * (k * (3 * N + 1) + i)
  refine ⟨(range k).image f, ?_, ?_⟩
  · have hf : Function.Injective f := by
      intro i j hij
      exact Nat.add_left_cancel (Nat.mul_left_cancel hD (Nat.add_left_cancel hij))
    rw [card_image_of_injective _ hf, card_range]
  intro s hs
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
  have hik := mem_range.mp hi
  have hlo : k * D * (3 * N + 1) < f i := by
    calc
      _ = D * (k * (3 * N + 1)) := by ring
      _ ≤ D * (k * (3 * N + 1) + i) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      _ < f i := by unfold f; omega
  have hhi : f i ≤ k * D * (3 * N + 2) := by
    have hmul := Nat.mul_lt_mul_of_pos_left
      (Nat.add_lt_add_left hik (k * (3 * N + 1))) hD
    rw [show k * D * (3 * N + 2) = D * (k * (3 * N + 1) + k) by ring]
    unfold f
    omega
  refine ⟨?_, hlo.le, hhi⟩
  constructor
  · refine lt_of_le_of_lt ?_ hlo
    rw [show 3 * k * D * N = k * D * (3 * N) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  · refine hhi.trans ?_
    rw [show 3 * k * D * (N + 1) = k * D * (3 * N + 3) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  · intro r hr hrN
    have hcop : (f i).Coprime D :=
      (Nat.coprime_add_mul_left_left _ _ _).mpr (Nat.coprime_one_left _)
    exact hcop.of_dvd_right (Nat.dvd_factorial hr hrN)

/-- A rectangle of parameters on which k copies always fit. -/
theorem Exchange.rectangle {t N : ℕ} {X Z : Finset ℕ}
    (e : Exchange t N X Z) (ht : 1 ≤ t) (htN : t ≤ N) (hprofit : Z.card < X.card)
    (k U V : ℕ) :
    let D := (N + 1).factorial
    k * (D * (3 * N) * t) ≤ U → U ≤ k * (D * (3 * N + 1) * t) →
    k * (D * (3 * N + 2) * N) ≤ V → V ≤ k * (D * (3 * N + 3) * N) →
    (V + 1) / 2 + independence U (F U V) + k ≤ M U V := by
  intro D hU₁ hU₂ hV₁ hV₂
  obtain ⟨R, hk, hR⟩ := scales_exist k N
  have hU : 3 * k * D * N * t ≤ U := by
    rw [show 3 * k * D * N * t = k * (D * (3 * N) * t) by ring]
    exact hU₁
  have hV : V ≤ 3 * k * D * N * (N + 1) := by
    rw [show 3 * k * D * N * (N + 1) = k * (D * (3 * N + 3) * N) by ring]
    exact hV₂
  have hfit : ∀ s ∈ R, U ≤ s * t ∧ s * N ≤ V := by
    intro s hs
    obtain ⟨_, hlo, hhi⟩ := hR s hs
    rw [← Nat.mul_assoc k, ← Nat.mul_assoc k] at hU₂ hV₁
    exact ⟨hU₂.trans (Nat.mul_le_mul_right _ hlo), (Nat.mul_le_mul_right _ hhi).trans hV₁⟩
  have hR' := fun s hs => (hR s hs).1
  have h := (e.copies ht htN hR' hU hV hfit).bound
  have hcard : (Lopez.copies R Z).card ≤ R.card * Z.card := by
    rw [← card_product]
    exact card_image_le
  have hgain : k * Z.card + k ≤ k * X.card := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left k hprofit
  rw [card_copies hR' e.bounded, hk] at h
  rw [hk] at hcard
  omega

end Lopez
