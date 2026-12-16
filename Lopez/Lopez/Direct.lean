import Lopez.Counterexample

/-!
# A restatement using only finite sets, arithmetic, and divisibility

The theorem `direct_counterexample` has no graph or extremum definitions in
its statement. It says that there exists one admissible set larger than
the conjectured bound for *every* possible choice of the extra even set.
-/

namespace Lopez

open Finset

private theorem direct_of_lt (t N : ℕ) (ht : 1 ≤ t)
    (h : (N + 1) / 2 + independence t (F t N) < M t N) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧
      (∀ a ∈ S, ∀ b ∈ S, t ≤ b - a → ¬ (b - a) ∣ b) ∧
      ∀ J : Finset ℕ, J ⊆ Icc 1 N →
        (∀ e ∈ J, Even e ∧ ∃ k m : ℕ, e = 2 ^ k * m ∧ Odd m ∧ m < t) →
        (∀ a ∈ J, ∀ b ∈ J, t ≤ b - a → ¬ (b - a) ∣ b) →
        (N + 1) / 2 + J.card < S.card := by
  obtain ⟨S, hS, hgood, hsize⟩ := exists_maximum t (Icc 1 N)
  refine ⟨S, hS, ?_, ?_⟩
  · intro a ha b hb hdiff
    exact hgood a ha b hb (Nat.lt_of_sub_pos (ht.trans hdiff)) hdiff
  intro J hJ he hg
  have hsub : J ⊆ F t N := by
    intro e he'
    obtain ⟨hev, k, m, hkm, hodd, hsmall⟩ := he e he'
    refine mem_filter.mpr ⟨hJ he', hev, ?_⟩
    have hm : ¬2 ∣ m := fun hd => Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hd)
    rw [hkm, oddPart, Nat.ordCompl_pow_mul_of_not_dvd k Nat.prime_two hm]
    exact hsmall
  have hadm : Admissible t J := fun a ha b hb _ => hg a ha b hb
  rw [hsize]
  exact (Nat.add_le_add_left (card_le_independence hsub hadm) _).trans_lt h

/-- One counterexample in the original variables. No evaluation of a
maximum over the entire interval is required. -/
theorem direct_counterexample :
    let t : ℕ := 10 ^ 32
    let N : ℕ := 523091811282223396869343721638232937860429880070403784704
    ∃ S : Finset ℕ, S ⊆ Icc 1 N ∧
      (∀ a ∈ S, ∀ b ∈ S, t ≤ b - a → ¬ (b - a) ∣ b) ∧
      ∀ J : Finset ℕ, J ⊆ Icc 1 N →
        (∀ e ∈ J, Even e ∧ ∃ k m : ℕ, e = 2 ^ k * m ∧ Odd m ∧ m < t) →
        (∀ a ∈ J, ∀ b ∈ J, t ≤ b - a → ¬ (b - a) ∣ b) →
        (N + 1) / 2 + J.card < S.card :=
  direct_of_lt Witness.T Witness.N (by decide) counterexample

end Lopez
