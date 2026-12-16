import Lopez.Scaling

/-!
# A positive interval of ratios with a linear discrepancy

Let [A,B] × [C,E] be a rectangle on which the exchange works, with k
disjoint copies working on its dilation by k. If A/C < B/E, then every
sufficiently large lattice point with ratio between A/C and B/E belongs
to one such dilation. The number of copies is at least a positive
constant times the interval length.
-/

namespace Lopez

/-- Rounding the scale down is harmless once the dilated intervals overlap. -/
private theorem fit_scale {A B C E U V : ℕ}
    (hc : 0 < C) (hce : C < E) (hbig : C * C ≤ V)
    (hl : A * V ≤ C * U) (hu : E * U ≤ B * V) :
    let k := V / C
    k * A ≤ U ∧ U ≤ k * B ∧ k * C ≤ V ∧ V ≤ k * E := by
  intro k
  have hk : C ≤ k := (Nat.le_div_iff_mul_le hc).mpr hbig
  have hcv : k * C ≤ V := Nat.div_mul_le_self _ _
  have hve : V ≤ k * E := by
    have h := Nat.lt_mul_div_succ V hc
    calc
      V ≤ C * (k + 1) := h.le
      _ = k * C + C := by ring
      _ ≤ k * C + k := Nat.add_le_add_left hk _
      _ = k * (C + 1) := (Nat.mul_succ _ _).symm
      _ ≤ k * E := Nat.mul_le_mul_left _ hce
  refine ⟨?_, ?_, hcv, hve⟩
  · apply Nat.le_of_mul_le_mul_left _ hc
    calc
      C * (k * A) = A * (k * C) := by ring
      _ ≤ A * V := Nat.mul_le_mul_left _ hcv
      _ ≤ C * U := hl
  · apply Nat.le_of_mul_le_mul_left _ (hc.trans hce)
    calc
      E * U ≤ B * V := hu
      _ ≤ B * (k * E) := Nat.mul_le_mul_left _ hve
      _ = E * (k * B) := by ring

/-- The four endpoints are arranged so that the interval of ratios has
strictly positive length. The difference of the cross-products is 2D²tN. -/
private theorem ratio_width (D t N : ℕ) (hD : 0 < D) (ht : 0 < t) (hN : 0 < N) :
    (D * (3 * N) * t) * (D * (3 * N + 3) * N) <
      (D * (3 * N + 1) * t) * (D * (3 * N + 2) * N) := by
  have hp : 0 < 2 * D * D * t * N :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hD) hD) ht) hN
  calc
    _ < (D * (3 * N) * t) * (D * (3 * N + 3) * N) + 2 * D * D * t * N :=
      Nat.lt_add_of_pos_right hp
    _ = _ := by ring

/-- Uniform gap at all sufficiently large lattice points in a closed
interval of ratios a/d ≤ U/V ≤ b/d, where 0 < a < b < d. -/
theorem Exchange.interval_gap {t N : ℕ} {X Z : Finset ℕ}
    (e : Exchange t N X Z) (ht : 1 ≤ t) (htN : t ≤ N) (hprofit : Z.card < X.card) :
    ∃ a b d : ℕ, 1 ≤ a ∧ a < b ∧ b < d ∧
      ∀ V : ℕ, d * d ≤ V → ∀ U : ℕ, a * V ≤ d * U → d * U ≤ b * V →
        (V + 1) / 2 + independence U (F U V) + V / d ≤ M U V := by
  let D := (N + 1).factorial
  let A := D * (3 * N) * t
  let B := D * (3 * N + 1) * t
  let C := D * (3 * N + 2) * N
  let E := D * (3 * N + 3) * N
  have hD : 0 < D := Nat.factorial_pos _
  have hN : 0 < N := ht.trans htN
  have ha : 0 < A := Nat.mul_pos (Nat.mul_pos hD (by omega)) ht
  have hc : 0 < C := Nat.mul_pos (Nat.mul_pos hD (by omega)) hN
  have hce : C < E := Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_left (by omega) hD) hN
  have he : 0 < E := hc.trans hce
  have hbe : B < E := by
    calc
      B ≤ D * (3 * N + 1) * N := Nat.mul_le_mul_left _ htN
      _ < E := Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left (by omega) hD) hN
  have hd : C ≤ C * E := Nat.le_mul_of_pos_right _ he
  refine ⟨A * E, B * C, C * E, Nat.mul_pos ha he, ratio_width D t N hD ht hN, ?_, ?_⟩
  · rw [Nat.mul_comm C E]
    exact Nat.mul_lt_mul_of_pos_right hbe hc
  intro V hV U h₁ h₂
  have hl : A * V ≤ C * U := by
    apply Nat.le_of_mul_le_mul_right _ he
    rw [Nat.mul_right_comm A V, Nat.mul_right_comm C U]
    exact h₁
  have hu : E * U ≤ B * V := by
    apply Nat.le_of_mul_le_mul_right _ hc
    rw [Nat.mul_right_comm E U, Nat.mul_comm E C, Nat.mul_right_comm B V]
    exact h₂
  obtain ⟨h₁, h₂, h₃, h₄⟩ := fit_scale hc hce ((Nat.mul_le_mul hd hd).trans hV) hl hu
  exact (Nat.add_le_add_left (Nat.div_le_div_left hd hc) _).trans
    (e.rectangle ht htN hprofit (V / C) U V h₁ h₂ h₃ h₄)

/-- Along the corner of the same rectangle, every positive integral
multiple works, even before the uniform bound takes effect. -/
theorem Exchange.linear_gap {t N : ℕ} {X Z : Finset ℕ}
    (e : Exchange t N X Z) (ht : 1 ≤ t) (htN : t ≤ N) (hprofit : Z.card < X.card) :
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧
      ∀ k : ℕ, 1 ≤ k →
        (k * b + 1) / 2 + independence (k * a) (F (k * a) (k * b)) + k ≤ M (k * a) (k * b) := by
  let D := (N + 1).factorial
  have hN : 0 < N := ht.trans htN
  have hD : 0 < D := Nat.factorial_pos _
  refine ⟨D * (3 * N) * t, D * (3 * N + 2) * N,
    Nat.mul_pos (Nat.mul_pos hD (by omega)) ht,
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) htN, ?_⟩
  intro k _
  apply e.rectangle ht htN hprofit k
  · exact le_rfl
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  · exact le_rfl
  · exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))

end Lopez
