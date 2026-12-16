import Lopez.Direct
import Lopez.Uniform

/-!
# Refuting Conjecture 6.1 of Manuel Lopez

* `Lopez.counterexample` is a strict inequality at explicit t and N.
* `Lopez.not_conjecture61` negates the universally quantified exact formula.
* `Lopez.linear_gap` shows that the discrepancy grows at least linearly
  along a fixed ray as both parameters vary.
* `Lopez.interval_gap` gives linear growth on an interval of ratios.
* `Lopez.all_large_thresholds` and `Lopez.all_large_lengths` cover every
  sufficiently large value of either parameter, varying the other one.
-/

namespace Lopez

/-- There are positive integers a ≤ b such that at (t,N) = (ka,kb)
the proposed value underestimates the true maximum by at least k. -/
theorem linear_gap :
    ∃ a b : ℕ, 1 ≤ a ∧ a ≤ b ∧
      ∀ k : ℕ, 1 ≤ k →
        (k * b + 1) / 2 + independence (k * a) (F (k * a) (k * b)) + k ≤ M (k * a) (k * b) :=
  Witness.exchange.linear_gap (by decide +kernel) (by decide +kernel)
    (by rw [Witness.sizes.1, Witness.sizes.2]; decide)

/-- Throughout a positive-width interval of ratios, the loss in the
proposed exact formula is at least a fixed positive fraction of N,
rounded down, for every sufficiently large N. -/
theorem interval_gap :
    ∃ a b d : ℕ, 1 ≤ a ∧ a < b ∧ b < d ∧
      ∀ N : ℕ, d * d ≤ N → ∀ t : ℕ, a * N ≤ d * t → d * t ≤ b * N →
        (N + 1) / 2 + independence t (F t N) + N / d ≤ M t N :=
  Witness.exchange.interval_gap (by decide +kernel) (by decide +kernel)
    (by rw [Witness.sizes.1, Witness.sizes.2]; decide)

/-- Every sufficiently large integer threshold admits a counterexample.
The lower bound on the gap grows at least linearly in that threshold. -/
theorem all_large_thresholds :
    ∃ a t₀ : ℕ, 1 ≤ a ∧ a ≤ t₀ ∧ ∀ t : ℕ, t₀ ≤ t → ∃ N : ℕ, t ≤ N ∧
      (N + 1) / 2 + independence t (F t N) + t / a ≤ M t N := by
  obtain ⟨a, b, d, ha, hab, hbd, h⟩ := interval_gap
  have hd : 0 < d := by omega
  refine ⟨a, d * a, by omega, ?_, ?_⟩
  · rw [Nat.mul_comm]
    exact Nat.le_mul_of_pos_right _ hd
  intro t ht
  let k := t / a
  have hk : d ≤ k := (Nat.le_div_iff_mul_le ha).mpr ht
  have htk : t ≤ b * k := by
    calc
      t ≤ a * (k + 1) := (Nat.lt_mul_div_succ t ha).le
      _ = a * k + a := Nat.mul_succ _ _
      _ ≤ a * k + k := Nat.add_le_add_left (by omega) _
      _ = (a + 1) * k := (Nat.succ_mul _ _).symm
      _ ≤ b * k := Nat.mul_le_mul_right _ hab
  refine ⟨d * k, htk.trans (Nat.mul_le_mul_right _ hbd.le), ?_⟩
  have hl : a * (d * k) ≤ d * t := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)
  have hu : d * t ≤ b * (d * k) := by
    rw [Nat.mul_left_comm b]
    exact Nat.mul_le_mul_left _ htk
  have hgap := h (d * k) (Nat.mul_le_mul_left _ hk) t hl hu
  rw [Nat.mul_div_cancel_left _ hd] at hgap
  exact hgap

/-- Every sufficiently large interval length admits a counterexample. -/
theorem all_large_lengths :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ N : ℕ, d * d ≤ N → ∃ t : ℕ, 1 ≤ t ∧ t ≤ N ∧
      (N + 1) / 2 + independence t (F t N) + N / d ≤ M t N := by
  obtain ⟨a, b, d, ha, hab, hbd, h⟩ := interval_gap
  have hd : 0 < d := by omega
  refine ⟨d, hd, ?_⟩
  intro N hN
  have hdN : d ≤ N := (Nat.le_mul_of_pos_right _ hd).trans hN
  let t := b * N / d
  have hu : d * t ≤ b * N := Nat.mul_div_le _ _
  have hl : a * N ≤ d * t := by
    have h1 := Nat.lt_mul_div_succ (b * N) hd
    have h2 := Nat.mul_le_mul_right N hab
    change b * N < d * (t + 1) at h1
    rw [Nat.mul_succ] at h1
    rw [Nat.succ_mul] at h2
    omega
  have hpos : 0 < d * t := (Nat.mul_pos ha (hd.trans_le hdN)).trans_le hl
  have hle : d * t ≤ d * N := hu.trans (Nat.mul_le_mul_right _ hbd.le)
  exact ⟨t, Nat.pos_of_mul_pos_left hpos, Nat.le_of_mul_le_mul_left hle hd, h N hN t hl hu⟩

end Lopez
