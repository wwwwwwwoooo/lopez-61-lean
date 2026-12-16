import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# The exact formula proposed by Manuel Lopez

Source: M. Lopez, *An upper bound … for Erdős Problem #635*, §§1, 5, 6.
https://github.com/jmanuellb/erdos-635-lean/blob/4d13b854fa881343206737f6724e6ecfdefc695f/note/note.md#L198

We use the same forbidden difference condition both on the interval and on
its induced subgraph on the even numbers whose odd part is below `t`.
-/

namespace Lopez
open Finset

/-- No pair with difference at least `t` that divides the larger endpoint. -/
def Admissible (t : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a < b → t ≤ b - a → ¬ (b - a) ∣ b

/-- The independence number of the graph induced on `V`. -/
noncomputable def independence (t : ℕ) (V : Finset ℕ) : ℕ := by
  classical
  exact (V.powerset.filter (Admissible t)).sup Finset.card

/-- Maximum size of a t-admissible subset of {1, …, N}. -/
noncomputable def M (t N : ℕ) : ℕ := independence t (Icc 1 N)

/-- The quotient by the largest power of two dividing a positive number. -/
def oddPart (x : ℕ) : ℕ := ordCompl[2] x

/-- The set F_t(N) of §5 of Lopez's note. -/
def F (t N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun e => Even e ∧ oddPart e < t

/-- Conjecture 6.1. Natural division in (N + 1) / 2 gives the ceiling of N/2. -/
def Conjecture61 : Prop :=
  ∀ t N : ℕ, 1 ≤ t → 1 ≤ N → M t N = (N + 1) / 2 + independence t (F t N)

/-- Two endpoints form a forbidden pair, in either order. -/
def Edge (t x y : ℕ) : Prop :=
  (x < y ∧ t ≤ y - x ∧ y - x ∣ y) ∨ (y < x ∧ t ≤ x - y ∧ x - y ∣ x)

theorem Edge.symm {t x y : ℕ} (h : Edge t x y) : Edge t y x := Or.symm h

theorem Edge.step {t x y : ℕ} (h : Edge t x y) :
    ∃ d, 0 < d ∧ t ≤ d ∧ d ∣ x ∧ (y = x + d ∨ x = y + d) := by
  rcases h with ⟨hlt, ht, hd⟩ | ⟨hlt, ht, hd⟩
  · have hx : y - x ∣ y - (y - x) := Nat.dvd_sub hd dvd_rfl
    rw [Nat.sub_sub_self hlt.le] at hx
    exact ⟨y - x, by omega, ht, hx, Or.inl (by omega)⟩
  · exact ⟨x - y, by omega, ht, hd, Or.inr (by omega)⟩

theorem edge_of_step {t x y d : ℕ} (hpos : 0 < d) (ht : t ≤ d) (hd : d ∣ x)
    (hxy : y = x + d ∨ x = y + d) : Edge t x y := by
  rcases hxy with h | h
  · left
    rw [show y - x = d by omega]
    exact ⟨by omega, ht, h ▸ Nat.dvd_add hd dvd_rfl⟩
  · right
    rw [show x - y = d by omega]
    exact ⟨by omega, ht, hd⟩

theorem admissible_iff {t : ℕ} {S : Finset ℕ} :
    Admissible t S ↔ ∀ x ∈ S, ∀ y ∈ S, ¬ Edge t x y := by
  constructor
  · intro h x hx y hy hxy
    rcases hxy with ⟨lt, ge, dv⟩ | ⟨lt, ge, dv⟩
    · exact h x hx y hy lt ge dv
    · exact h y hy x hx lt ge dv
  · intro h x hx y hy lt ge dv
    exact h x hx y hy (.inl ⟨lt, ge, dv⟩)

theorem Admissible.union {t : ℕ} {S T : Finset ℕ} (hs : Admissible t S)
    (ht : Admissible t T) (h : ∀ x ∈ S, ∀ y ∈ T, ¬ Edge t x y) :
    Admissible t (S ∪ T) := by
  refine admissible_iff.mpr fun x hx y hy e => ?_
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact admissible_iff.mp hs x hx y hy e
  · exact h x hx y hy e
  · exact h y hy x hx e.symm
  · exact admissible_iff.mp ht x hx y hy e

theorem exists_maximum (t : ℕ) (V : Finset ℕ) :
    ∃ S ⊆ V, Admissible t S ∧ S.card = independence t V := by
  classical
  have he : ∅ ∈ V.powerset.filter (Admissible t) := by simp [Admissible]
  obtain ⟨S, hS, hcard⟩ := exists_mem_eq_sup _ ⟨∅, he⟩ Finset.card
  obtain ⟨hsub, hgood⟩ := mem_filter.mp hS
  exact ⟨S, mem_powerset.mp hsub, hgood, hcard.symm⟩

theorem card_le_independence {t : ℕ} {V S : Finset ℕ}
    (hsub : S ⊆ V) (h : Admissible t S) : S.card ≤ independence t V := by
  classical
  exact le_sup (f := Finset.card) (mem_filter.mpr ⟨mem_powerset.mpr hsub, h⟩)

/-- Odd numbers from 1 to N. -/
def odds (N : ℕ) : Finset ℕ := (Icc 1 N).filter Odd

theorem card_odds (N : ℕ) : (odds N).card = (N + 1) / 2 := by
  have he : odds N = (range ((N + 1) / 2)).image (fun k => 2*k + 1) := by
    ext x
    simp only [odds, mem_filter, mem_Icc, Nat.odd_iff, mem_image, mem_range]
    constructor
    · intro h
      exact ⟨x / 2, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      omega
  rw [he, card_image_of_injective _ (by intro a b h; dsimp at h; omega), card_range]


/-- A family of even vertices `X` can replace the odd vertices `Z` without
disturbing any admissible subset of `F t N`. We only need the odd
neighbourhood to be *contained in* `Z`. -/
structure Exchange (t N : ℕ) (X Z : Finset ℕ) : Prop where
  bounded : X ⊆ Icc 1 N
  admissible : Admissible t X
  even : ∀ x ∈ X, Even x
  large : ∀ x ∈ X, t ≤ oddPart x
  neighbours : ∀ x ∈ X, ∀ y ∈ Icc 1 N, Edge t x y →
    (Odd y → y ∈ Z) ∧ (Even y → t ≤ oddPart y)

/-- An odd endpoint of a forbidden pair forces an odd divisor at least `t`
on the other endpoint, and that other endpoint must be even. -/
theorem Edge.fromOdd {t x y : ℕ} (e : Edge t x y) (hx : Odd x) (hy : 0 < y) :
    Even y ∧ t ≤ oddPart y := by
  obtain ⟨d, _, ht, hd, hxy⟩ := e.step
  have hodd : ¬2 ∣ d := fun h => Nat.not_even_iff_odd.mpr hx (even_iff_two_dvd.mpr (h.trans hd))
  have hdiv : d ∣ y := by
    rcases hxy with h | h
    · rw [h]
      exact Nat.dvd_add hd dvd_rfl
    · rw [show y = x - d by omega]
      exact Nat.dvd_sub hd dvd_rfl
  refine ⟨?_, ht.trans (Nat.le_of_dvd (Nat.ordCompl_pos 2 hy.ne')
    (Nat.dvd_ordCompl_of_dvd_not_dvd hdiv hodd))⟩
  rw [Nat.odd_iff] at hx
  rw [Nat.even_iff]
  omega

/-- The exchange bound holds without evaluating either independence number. -/
theorem Exchange.bound {t N : ℕ} {X Z : Finset ℕ} (e : Exchange t N X Z) :
    (N + 1) / 2 + independence t (F t N) + X.card ≤ M t N + Z.card := by
  obtain ⟨S, hsub, hS, hc⟩ := exists_maximum t (F t N)
  have sInfo : ∀ s ∈ S, s ∈ Icc 1 N ∧ Even s ∧ oddPart s < t :=
    fun _ hs => mem_filter.mp (hsub hs)
  let O := odds N \ Z
  have oInfo : ∀ o ∈ O, (o ∈ Icc 1 N ∧ Odd o) ∧ o ∉ Z := by
    intro o ho
    exact ⟨mem_filter.mp (mem_sdiff.mp ho).1, (mem_sdiff.mp ho).2⟩
  have hO : Admissible t O := by
    refine admissible_iff.mpr fun x hx y hy edge => ?_
    have hy' := oInfo y hy
    exact Nat.not_even_iff_odd.mpr hy'.1.2 (edge.fromOdd (oInfo x hx).1.2 (mem_Icc.mp hy'.1.1).1).1
  have hOS : Admissible t (O ∪ S) := by
    refine hO.union hS fun x hx y hy edge => ?_
    have hy' := sInfo y hy
    exact (edge.fromOdd (oInfo x hx).1.2 (mem_Icc.mp hy'.1).1).2.not_gt hy'.2.2
  have hAll : Admissible t (X ∪ (O ∪ S)) := by
    refine e.admissible.union hOS fun x hx y hy edge => ?_
    rcases mem_union.mp hy with hy | hy
    · have h := oInfo y hy
      exact h.2 ((e.neighbours x hx y h.1.1 edge).1 h.1.2)
    · have h := sInfo y hy
      exact ((e.neighbours x hx y h.1 edge).2 h.2.1).not_gt h.2.2
  have hI : X ∪ (O ∪ S) ⊆ Icc 1 N := by
    exact union_subset e.bounded (union_subset
      (fun y hy => (oInfo y hy).1.1) (fun y hy => (sInfo y hy).1))
  have hd : Disjoint X (O ∪ S) := by
    refine disjoint_left.mpr fun x hx h => ?_
    rcases mem_union.mp h with h | h
    · exact Nat.not_even_iff_odd.mpr (oInfo x h).1.2 (e.even x hx)
    · exact (e.large x hx).not_gt (sInfo x h).2.2
  have hd' : Disjoint O S :=
    disjoint_left.mpr fun x hx hs => Nat.not_even_iff_odd.mpr (oInfo x hx).1.2 (sInfo x hs).2.1
  have hm : (X ∪ (O ∪ S)).card ≤ M t N := card_le_independence hI hAll
  rw [card_union_of_disjoint hd, card_union_of_disjoint hd', hc] at hm
  have ho : (odds N).card ≤ O.card + Z.card := card_le_card_sdiff_add_card
  rw [card_odds] at ho
  omega

end Lopez
