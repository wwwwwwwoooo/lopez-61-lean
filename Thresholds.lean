import Lopez61

/-! Exact threshold range for the fixed three vertices and two excluded odds. -/
set_option autoImplicit false

namespace Lopez61.Range
open Witness Cert

def lower : Nat := 15479362044417857045715362943950
def upper : Nat := 886151997189943914116283202246716075

/-- Test steps at the lower threshold and require large odd parts at the upper one. -/
def rangeOK (x k : Nat) (ps : List Nat) : Bool :=
  (List.range (k + 1)).all fun i =>
    (subproducts ps).all fun s =>
      let d := 2 ^ i * s
      decide (d < lower) || (endpointOK upper N lo hi (x - d) && endpointOK upper N lo hi (x + d))

theorem range_spec {t x k : Nat} {ps : List Nat}
    (hl : lower ≤ t) (hu : t ≤ upper)
    (hp : ∀ p ∈ ps, Prime p) (hx : x = 2 ^ k * ps.prod)
    (hc : rangeOK x k ps = true) : Good t N lo hi x := by
  intro y h1 hN e
  obtain ⟨d, ht, hd, hxy⟩ := e
  rw [hx] at hd
  obtain ⟨r, s, hr, hs, rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨i, hi', rfl⟩ := dvdpow hr
  have h := List.all_eq_true.mp (List.all_eq_true.mp hc i
    (List.mem_range.mpr (Nat.lt_succ_of_le hi'))) s (mem_subproducts hp hs)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have hboth := h.resolve_left (Nat.not_lt.mpr (Nat.le_trans hl ht))
  have hyok : endpointOK upper N lo hi y = true := by
    rcases hxy with hxy | hxy
    · rw [hxy]
      exact hboth.2
    · rw [show y = x - 2 ^ i * s by omega]
      exact hboth.1
  have hend := of_decide_eq_true hyok h1 hN
  refine ⟨hend.1, fun hy => ?_⟩
  obtain ⟨r, hr, hd, ht'⟩ := large_spec (hend.2 hy)
  exact ⟨r, hr, hd, Nat.le_trans hu ht'⟩

private theorem firstOK {t : Nat} (hl : lower ≤ t) (hu : t ≤ upper) : Good t N lo hi x₁ := by
  refine range_spec (ps := [193707721, 761838257287, 2147483647, 715827883])
    (k := 61) hl hu ?_ (by decide +kernel) (by decide +kernel)
  simp [prime193707721, prime761838257287, prime2147483647, prime715827883]

private theorem middleOK {t : Nat} (hl : lower ≤ t) (hu : t ≤ upper) : Good t N lo hi x₂ := by
  refine range_spec (ps := [2147483647, 715827883, 2305843009213693951])
    (k := 67) hl hu ?_ (by decide +kernel) (by decide +kernel)
  simp [prime2147483647, prime715827883, prime2305843009213693951]

private theorem lastOK {t : Nat} (hl : lower ≤ t) (hu : t ≤ upper) : Good t N lo hi x₃ := by
  refine range_spec (ps := [7327657, 6713103182899, 2305843009213693951])
    (k := 62) hl hu ?_ (by decide +kernel) (by decide +kernel)
  simp [prime7327657, prime6713103182899, prime2305843009213693951]

def Fits (t : Nat) : Prop :=
  Admissible t N X ∧ (∀ x ∈ X, x % 2 = 0 ∧ Large t x) ∧ (∀ x ∈ X, Good t N lo hi x)

theorem fits {t : Nat} (hl : lower ≤ t) (hu : t ≤ upper) : Fits t := by
  have ha : Admissible lower N X := by unfold Admissible X; decide +kernel
  refine ⟨⟨ha.1, ha.2.1, fun a h b g l ht => ha.2.2 a h b g l (Nat.le_trans hl ht)⟩, ?_, ?_⟩
  · intro x hx
    have h : x % 2 = 0 ∧ largeOK upper x = true := by
      simp [X] at hx
      rcases hx with rfl | rfl | rfl <;> decide +kernel
    obtain ⟨d, ho, hd, hle⟩ := large_spec h.2
    exact ⟨h.1, d, ho, hd, Nat.le_trans hu hle⟩
  · simp [X, firstOK hl hu, middleOK hl hu, lastOK hl hu]

theorem range_counterexample {t : Nat} (hl : lower ≤ t) (hu : t ≤ upper) :
    ∀ J, Extra t N J → ∃ S, Admissible t N S ∧ (N + 1) / 2 + J.length < S.length := by
  obtain ⟨ha, hb, hc⟩ := fits hl hu
  exact fun _ hj => enlarge hj ha rfl hb hc

/-- Outside this interval the specified exchange fails a neighbour test. -/
theorem exact_range (t : Nat) : Fits t ↔ lower ≤ t ∧ t ≤ upper := by
  refine ⟨fun h => ?_, fun h => fits h.1 h.2⟩
  constructor
  · let d := lower - 1
    let y := x₃ - d
    by_cases ht : lower ≤ t
    · exact ht
    have hs : Step t x₃ y :=
      ⟨d, by unfold d; omega, by decide +kernel, Or.inr (by decide +kernel)⟩
    have he := (h.2.2 x₃ (by decide) y (by decide +kernel) (by decide +kernel) hs).1
      (by decide +kernel)
    exact False.elim ((show ¬ (y = lo ∨ y = hi) by decide +kernel) he)
  · let d : Nat := 340282366920938463315800654842091798528
    let y := x₂ - d
    have hbound : t ≤ v := by
      by_cases hv : t ≤ v
      · exact hv
      have hex : Extra t N [x₂] := by
        refine ⟨?_, ?_⟩
        · simp [Admissible, show 1 ≤ x₂ by decide +kernel, show x₂ ≤ N by decide +kernel]
        · intro x hx
          obtain rfl := List.mem_singleton.mp hx
          exact ⟨by decide +kernel, 67, v, by decide +kernel, by decide +kernel, by omega⟩
      exact False.elim ((h.2.1 x₂ (by decide)).2.excludes hex (by simp))
    have hs : Step t x₂ y :=
      ⟨d, Nat.le_trans hbound (by decide +kernel), by decide +kernel, Or.inr (by decide +kernel)⟩
    have he := (h.2.2 x₂ (by decide) y (by decide +kernel) (by decide +kernel) hs).2
      (by decide +kernel)
    by_cases ht : t ≤ upper
    · exact ht
    have hex : Extra t N [y] := by
      refine ⟨?_, ?_⟩
      · simp [Admissible, show 1 ≤ y by decide +kernel, show y ≤ N by decide +kernel]
      · intro x hx
        obtain rfl := List.mem_singleton.mp hx
        exact ⟨by decide +kernel, 69, upper, by decide +kernel, by decide +kernel, by omega⟩
    exact False.elim (he.excludes hex (by simp))

end Lopez61.Range
#print axioms Lopez61.Range.range_counterexample
#print axioms Lopez61.Range.exact_range
