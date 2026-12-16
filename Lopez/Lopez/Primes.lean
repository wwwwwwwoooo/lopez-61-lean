import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Factors
import Mathlib.Tactic.NormNum.Prime

/-!
# Primality certificates for the three odd parts

Each list below factors the predecessor of a candidate prime. The second
argument is a Lucas witness. All modular computations reduce in the kernel.
-/

namespace Lopez.Certificate

/-- Read the low `bits` bits of `e` by repeated squaring. -/
private def powerMod (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | bits + 1, e => (a ^ (e % 2) * (powerMod p a bits (e / 2)) ^ 2) % p

private theorem powerMod_spec (p a bits e : ℕ) (h : e < 2 ^ bits) :
    (powerMod p a bits e : ZMod p) = (a : ZMod p) ^ e := by
  induction bits generalizing e with
  | zero =>
    rw [pow_zero] at h
    have he : e = 0 := by omega
    simp [he, powerMod]
  | succ k ih =>
    rw [pow_succ] at h
    have hhalf : e / 2 < 2 ^ k := by omega
    rw [powerMod, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      ih _ hhalf, ← pow_mul, ← pow_add, Nat.mul_comm (e / 2), Nat.mod_add_div]

private theorem certifyPrime (p a : ℕ) (factors : List ℕ)
    (hp : 1 < p) (hsize : p < 2 ^ 64)
    (hf : factors.prod = p - 1) (hpr : ∀ q ∈ factors, Nat.Prime q)
    (ht : powerMod p a 64 (p - 1) = 1)
    (hs : ∀ q ∈ factors, powerMod p a 64 ((p - 1) / q) % p ≠ 1) : Nat.Prime p := by
  have h : p - 1 < 2 ^ 64 := lt_of_le_of_lt (Nat.sub_le _ _) hsize
  have : Fact (1 < p) := ⟨hp⟩
  apply lucas_primality p (a : ZMod p)
  · rw [← powerMod_spec _ _ _ _ h, ht, Nat.cast_one]
  · intro q hq hdiv
    rw [← hf] at hdiv
    have hmem := mem_list_primes_of_dvd_prod hq.prime
      (fun r hr => (hpr r hr).prime) hdiv
    intro he
    rw [← powerMod_spec p a 64 _ ((Nat.div_le_self _ _).trans_lt h)] at he
    apply hs q hmem
    simpa only [ZMod.val_natCast, ZMod.val_one] using congrArg ZMod.val he

private theorem prime1058389 : Nat.Prime 1058389 := by
  refine certifyPrime _ 2 [2, 2, 3, 89, 991]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  norm_num

theorem prime7327657 : Nat.Prime 7327657 := by
  refine certifyPrime _ 19 [2, 2, 2, 3, 3, 7, 7, 31, 67]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  norm_num

theorem prime193707721 : Nat.Prime 193707721 := by
  refine certifyPrime _ 59 [2, 2, 2, 3, 3, 3, 5, 67, 2677]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  norm_num

theorem prime715827883 : Nat.Prime 715827883 := by
  refine certifyPrime _ 5 [2, 3, 7, 11, 31, 151, 331]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  norm_num

theorem prime2147483647 : Nat.Prime 2147483647 := by
  refine certifyPrime _ 7 [2, 3, 3, 7, 11, 31, 151, 331]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  norm_num

private theorem prime2385608807 : Nat.Prime 2385608807 := by
  refine certifyPrime _ 5 [2, 7, 7, 23, 1058389]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime1058389]
  norm_num

theorem prime761838257287 : Nat.Prime 761838257287 := by
  refine certifyPrime _ 3 [2, 3, 3, 29, 67, 2551, 8539]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  norm_num

theorem prime6713103182899 : Nat.Prime 6713103182899 := by
  refine certifyPrime _ 19 [2, 3, 7, 67, 2385608807]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  simp [prime2385608807]
  norm_num

theorem prime2305843009213693951 : Nat.Prime 2305843009213693951 := by
  refine certifyPrime _ 37 [2, 3, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321]
    (by decide) (by decide) (by decide) ?_ (by decide +kernel) (by decide +kernel)
  norm_num

end Lopez.Certificate
