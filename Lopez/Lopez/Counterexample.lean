import Lopez.Divisors
import Lopez.Primes

/-!
# A counterexample to Lopez's Conjecture 6.1

Three even integers have just two odd neighbours in the interval and
no neighbours in F. They form an admissible triple. This improves the
proposed maximum by at least one, without computing the independence
number of the induced subgraph on F.
-/

namespace Lopez

open Finset Certificate

namespace Witness

/-- The exponents 61, 67, 62 give overlapping lower and upper neighbours. -/
def A : ℕ := 2 ^ 61
def B : ℕ := 2 ^ 67
def C : ℕ := 2 ^ 62

def u : ℕ := (B - 1) * ((C - 1) / 3)
def v : ℕ := (A - 1) * ((C - 1) / 3)
def w : ℕ := (A - 1) * ((B + 1) / 3)

def x₁ : ℕ := A * u
def x₂ : ℕ := B * v
def x₃ : ℕ := C * w

def lo : ℕ := (B - 1) * v
def hi : ℕ := (B + 1) * v

def X : Finset ℕ := {x₁, x₂, x₃}
def Z : Finset ℕ := {lo, hi}
def T : ℕ := 10 ^ 32
def N : ℕ := x₁

theorem overlaps : x₁ - u = lo ∧ x₂ - v = lo ∧ x₂ + v = hi ∧ x₃ - w = hi := by
  decide +kernel

theorem sizes : X.card = 3 ∧ Z.card = 2 := by decide +kernel

private theorem first : ∀ y ∈ Icc 1 N, Edge T x₁ y →
    (Odd y → y ∈ Z) ∧ (Even y → T ≤ oddPart y) := by
  refine stepsOK_spec (ps := [193707721, 761838257287, 2147483647, 715827883])
    (k := 61) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime193707721, prime761838257287, prime2147483647, prime715827883]

private theorem middle : ∀ y ∈ Icc 1 N, Edge T x₂ y →
    (Odd y → y ∈ Z) ∧ (Even y → T ≤ oddPart y) := by
  refine stepsOK_spec (ps := [2147483647, 715827883, 2305843009213693951])
    (k := 67) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime2147483647, prime715827883, prime2305843009213693951]

private theorem last : ∀ y ∈ Icc 1 N, Edge T x₃ y →
    (Odd y → y ∈ Z) ∧ (Even y → T ≤ oddPart y) := by
  refine stepsOK_spec (ps := [7327657, 6713103182899, 2305843009213693951])
    (k := 62) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime7327657, prime6713103182899, prime2305843009213693951]

theorem exchange : Exchange T N X Z := by
  constructor
  · intro x hx
    rw [mem_Icc]
    simp only [X, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel
  · intro x hx y hy
    simp only [X, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> decide +kernel
  · intro x hx
    rw [Nat.even_iff]
    simp only [X, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> decide +kernel
  · intro x hx
    simp only [X, mem_insert, mem_singleton] at hx
    refine le_trans ?_ (lowerOdd_le x ?_)
    all_goals rcases hx with rfl | rfl | rfl <;> decide +kernel
  · intro x hx
    simp only [X, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact first
    · exact middle
    · exact last

end Witness

open Witness

/-- At t = 10^32 the proposed answer is strictly too small. -/
theorem counterexample :
    (N + 1) / 2 + independence T (F T N) < M T N := by
  have h := exchange.bound
  rw [sizes.1, sizes.2] at h
  omega

/-- Manuel Lopez's Conjecture 6.1 is false. -/
theorem not_conjecture61 : ¬ Conjecture61 := by
  intro h
  exact counterexample.ne (h T N (by decide) (by decide)).symm

end Lopez
