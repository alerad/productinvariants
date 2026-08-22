import ProductInvariants.Prime.TailBound
import Mathlib.RingTheory.Polynomial.Basic

open MeasureTheory intervalIntegral Polynomial

set_option maxRecDepth 100000

namespace ProductInvariants.Certified

/-- The directed prime constant is below every finite prime truncation. -/
theorem Lambda_le_prime_truncation (N : ℕ) :
    Lambda ≤ phaseIntegral (primeSetUpTo N) := by
  simpa [Lambda, primeSetUpTo] using
    directedPhaseIntegral_le_truncation Nat.Prime N

noncomputable def phasePoly (S : Finset ℕ) : Polynomial ℝ :=
  ∏ n ∈ S, (1 - Polynomial.X ^ n)

noncomputable def polyIntegral (p : Polynomial ℝ) : ℝ :=
  ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i / ((i : ℝ) + 1)

theorem integral_polynomial_eq_polyIntegral (p : Polynomial ℝ) :
    (∫ u in (0 : ℝ)..1, p.eval u) = polyIntegral p := by
  unfold polyIntegral
  have hfun : (fun u : ℝ => p.eval u) =
      fun u : ℝ => ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * u ^ i := by
    funext u
    rw [Polynomial.eval_eq_sum_range]
  rw [hfun]
  rw [intervalIntegral.integral_finset_sum]
  · refine Finset.sum_congr rfl ?_
    intro i _hi
    rw [intervalIntegral.integral_const_mul]
    rw [integral_pow]
    have hpow : (1 : ℝ) ^ (i + 1) - (0 : ℝ) ^ (i + 1) = 1 := by
      rw [one_pow, zero_pow (Nat.succ_ne_zero i), sub_zero]
    rw [hpow]
    rw [div_eq_mul_inv]
    ring
  · intro i _hi
    exact ((continuous_const.mul (continuous_id.pow i))).intervalIntegrable 0 1

theorem phasePoly_eval (S : Finset ℕ) (u : ℝ) :
    (phasePoly S).eval u = phaseProduct S u := by
  unfold phasePoly phaseProduct
  rw [Polynomial.eval_prod]
  refine Finset.prod_congr rfl ?_
  intro n _hn
  simp

theorem phaseIntegral_eq_polyIntegral (S : Finset ℕ) :
    phaseIntegral S = polyIntegral (phasePoly S) := by
  unfold phaseIntegral
  rw [← integral_polynomial_eq_polyIntegral (phasePoly S)]
  apply intervalIntegral.integral_congr
  intro u _hu
  exact (phasePoly_eval S u).symm

/-! ## Computable integer-polynomial certificates -/

abbrev IPoly := List ℤ

def IPoly.evalFrom : IPoly → ℕ → ℝ → ℝ
  | [], _k, _u => 0
  | c :: cs, k, u => (c : ℝ) * u ^ k + IPoly.evalFrom cs (k + 1) u

def IPoly.integralFrom : IPoly → ℕ → ℚ
  | [], _k => 0
  | c :: cs, k => (c : ℚ) / ((k : ℚ) + 1) + IPoly.integralFrom cs (k + 1)

def IPoly.neg : IPoly → IPoly
  | [] => []
  | c :: cs => (-c) :: IPoly.neg cs

def IPoly.sub : IPoly → IPoly → IPoly
  | [], q => IPoly.neg q
  | p, [] => p
  | c :: cs, d :: ds => (c - d) :: IPoly.sub cs ds

def IPoly.shift (m : ℕ) (p : IPoly) : IPoly :=
  List.replicate m 0 ++ p

def IPoly.mulOneMinus (p : IPoly) (m : ℕ) : IPoly :=
  IPoly.sub p (IPoly.shift m p)

def IPoly.ofFactors : List ℕ → IPoly
  | [] => [1]
  | m :: ms => IPoly.mulOneMinus (IPoly.ofFactors ms) m

def primeFactorsUpTo (N : ℕ) : List ℕ :=
  (primeSetUpTo N).sort (· ≤ ·)

def primePhaseIPoly (N : ℕ) : IPoly :=
  IPoly.ofFactors (primeFactorsUpTo N)

def primePhaseIntegralRat (N : ℕ) : ℚ :=
  IPoly.integralFrom (primePhaseIPoly N) 0

def oddPrimeFactorsUpTo (N : ℕ) : List ℕ :=
  ((primeSetUpTo N).filter (fun p => p ≠ 2)).sort (· ≤ ·)

def oddPrimePhaseIPoly (N : ℕ) : IPoly :=
  IPoly.ofFactors (oddPrimeFactorsUpTo N)

def sandwichErrorIPoly (N m : ℕ) : IPoly :=
  IPoly.shift m (oddPrimePhaseIPoly N)

def sandwichErrorIntegralRat (N m : ℕ) : ℚ :=
  IPoly.integralFrom (sandwichErrorIPoly N m) 0

def sandwichLowerRat (N m : ℕ) : ℚ :=
  primePhaseIntegralRat N - sandwichErrorIntegralRat N m

theorem IPoly.evalFrom_neg (p : IPoly) (k : ℕ) (u : ℝ) :
    IPoly.evalFrom (IPoly.neg p) k u = -IPoly.evalFrom p k u := by
  induction p generalizing k with
  | nil => simp [IPoly.neg, IPoly.evalFrom]
  | cons c cs ih =>
      simp [IPoly.neg, IPoly.evalFrom, ih]
      ring

theorem IPoly.evalFrom_sub (p q : IPoly) (k : ℕ) (u : ℝ) :
    IPoly.evalFrom (IPoly.sub p q) k u =
      IPoly.evalFrom p k u - IPoly.evalFrom q k u := by
  induction p generalizing q k with
  | nil =>
      simp [IPoly.sub, IPoly.evalFrom, IPoly.evalFrom_neg]
  | cons c cs ih =>
      cases q with
      | nil => simp [IPoly.sub, IPoly.evalFrom]
      | cons d ds =>
          simp [IPoly.sub, IPoly.evalFrom, ih]
          ring

set_option linter.flexible false in
theorem IPoly.evalFrom_shift_add (p : IPoly) (m k : ℕ) (u : ℝ) :
    IPoly.evalFrom (IPoly.shift m p) k u = IPoly.evalFrom p (k + m) u := by
  induction m generalizing k with
  | zero => simp [IPoly.shift]
  | succ m ih =>
      change IPoly.evalFrom (0 :: (List.replicate m 0 ++ p)) k u =
        IPoly.evalFrom p (k + (m + 1)) u
      simp [IPoly.evalFrom]
      change IPoly.evalFrom (IPoly.shift m p) (k + 1) u =
        IPoly.evalFrom p (k + (m + 1)) u
      rw [ih (k + 1)]
      congr 1
      omega

set_option linter.flexible false in
theorem IPoly.evalFrom_add_eq_pow_mul (p : IPoly) (m k : ℕ) (u : ℝ) :
    IPoly.evalFrom p (k + m) u = u ^ m * IPoly.evalFrom p k u := by
  induction p generalizing k with
  | nil =>
      simp [IPoly.evalFrom]
  | cons c cs ih =>
      simp [IPoly.evalFrom]
      rw [pow_add]
      have hidx : k + m + 1 = k + 1 + m := by omega
      rw [hidx, ih (k + 1)]
      ring

theorem IPoly.evalFrom_shift_zero (p : IPoly) (m : ℕ) (u : ℝ) :
    IPoly.evalFrom (IPoly.shift m p) 0 u = u ^ m * IPoly.evalFrom p 0 u := by
  rw [IPoly.evalFrom_shift_add]
  simpa using IPoly.evalFrom_add_eq_pow_mul p m 0 u

theorem IPoly.evalFrom_mulOneMinus (p : IPoly) (m : ℕ) (u : ℝ) :
    IPoly.evalFrom (IPoly.mulOneMinus p m) 0 u =
      IPoly.evalFrom p 0 u * (1 - u ^ m) := by
  unfold IPoly.mulOneMinus
  rw [IPoly.evalFrom_sub, IPoly.evalFrom_shift_zero]
  ring

theorem IPoly.evalFrom_ofFactors (factors : List ℕ) (u : ℝ) :
    IPoly.evalFrom (IPoly.ofFactors factors) 0 u =
      (factors.map fun m => (1 - u ^ m)).prod := by
  induction factors with
  | nil => simp [IPoly.ofFactors, IPoly.evalFrom]
  | cons m ms ih =>
      simp [IPoly.ofFactors, IPoly.evalFrom_mulOneMinus, ih]
      ring

set_option linter.flexible false in
theorem IPoly.continuous_evalFrom (p : IPoly) (k : ℕ) :
    Continuous (fun u : ℝ => IPoly.evalFrom p k u) := by
  induction p generalizing k with
  | nil =>
      change Continuous (fun _ : ℝ => (0 : ℝ))
      exact continuous_const
  | cons c cs ih =>
      simp [IPoly.evalFrom]
      exact (continuous_const.mul (continuous_id.pow k)).add (ih (k + 1))

set_option linter.flexible false in
theorem IPoly.integral_evalFrom (p : IPoly) (k : ℕ) :
    (∫ u in (0 : ℝ)..1, IPoly.evalFrom p k u) =
      (IPoly.integralFrom p k : ℝ) := by
  induction p generalizing k with
  | nil =>
      simp [IPoly.evalFrom, IPoly.integralFrom]
  | cons c cs ih =>
      simp [IPoly.evalFrom, IPoly.integralFrom]
      have hmono :
          (∫ u in (0 : ℝ)..1, (c : ℝ) * u ^ k) =
            (c : ℝ) / ((k : ℝ) + 1) := by
        rw [intervalIntegral.integral_const_mul]
        rw [integral_pow]
        have hpow : (1 : ℝ) ^ (k + 1) - (0 : ℝ) ^ (k + 1) = 1 := by
          rw [one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
        rw [hpow]
        rw [div_eq_mul_inv]
        ring
      rw [intervalIntegral.integral_add]
      · rw [hmono, ih]
      · exact ((continuous_const.mul (continuous_id.pow k))).intervalIntegrable 0 1
      · exact (IPoly.continuous_evalFrom cs (k + 1)).intervalIntegrable 0 1

theorem primePhaseIPoly_eval (N : ℕ) (u : ℝ) :
    IPoly.evalFrom (primePhaseIPoly N) 0 u = phaseProduct (primeSetUpTo N) u := by
  unfold primePhaseIPoly primeFactorsUpTo
  rw [IPoly.evalFrom_ofFactors]
  have hperm :
      @List.Perm ℝ
        (((primeSetUpTo N).sort (· ≤ ·)).map (fun n => (1 - u ^ n)))
        ((primeSetUpTo N).toList.map (fun n => (1 - u ^ n))) :=
    (Finset.sort_perm_toList (primeSetUpTo N) (· ≤ ·)).map _
  have hprod := hperm.prod_eq
  rw [hprod]
  simp [phaseProduct]

theorem oddPrimePhaseIPoly_eval (N : ℕ) (u : ℝ) :
    IPoly.evalFrom (oddPrimePhaseIPoly N) 0 u =
      phaseProduct ((primeSetUpTo N).filter (fun p => p ≠ 2)) u := by
  unfold oddPrimePhaseIPoly oddPrimeFactorsUpTo
  rw [IPoly.evalFrom_ofFactors]
  have hperm :
      @List.Perm ℝ
        ((((primeSetUpTo N).filter (fun p => p ≠ 2)).sort (· ≤ ·)).map (fun n => (1 - u ^ n)))
        (((primeSetUpTo N).filter (fun p => p ≠ 2)).toList.map
          (fun n => (1 - u ^ n))) := by
    exact (Finset.sort_perm_toList ((primeSetUpTo N).filter (fun p => p ≠ 2)) (· ≤ ·)).map _
  have hprod := hperm.prod_eq
  rw [hprod]
  simp [phaseProduct]

theorem phaseIntegral_primeSetUpTo_eq_rat (N : ℕ) :
    phaseIntegral (primeSetUpTo N) = (primePhaseIntegralRat N : ℝ) := by
  unfold phaseIntegral primePhaseIntegralRat
  rw [← IPoly.integral_evalFrom (primePhaseIPoly N) 0]
  apply intervalIntegral.integral_congr
  intro u _hu
  exact (primePhaseIPoly_eval N u).symm

noncomputable def sandwichLowerFun (N m : ℕ) (u : ℝ) : ℝ :=
  phaseProduct (primeSetUpTo N) u -
    u ^ m * phaseProduct ((primeSetUpTo N).filter (fun p => p ≠ 2)) u

theorem sandwichErrorIPoly_eval (N m : ℕ) (u : ℝ) :
    IPoly.evalFrom (sandwichErrorIPoly N m) 0 u =
      u ^ m * phaseProduct ((primeSetUpTo N).filter (fun p => p ≠ 2)) u := by
  unfold sandwichErrorIPoly
  rw [IPoly.evalFrom_shift_zero, oddPrimePhaseIPoly_eval]

theorem integral_sandwichLowerFun_eq_rat (N m : ℕ) :
    (∫ u in (0 : ℝ)..1, sandwichLowerFun N m u) =
      (sandwichLowerRat N m : ℝ) := by
  have hmain :
      (∫ u in (0 : ℝ)..1, phaseProduct (primeSetUpTo N) u) =
        (primePhaseIntegralRat N : ℝ) := by
    simpa [phaseIntegral] using phaseIntegral_primeSetUpTo_eq_rat N
  have herror :
      (∫ u in (0 : ℝ)..1,
          u ^ m * phaseProduct ((primeSetUpTo N).filter (fun p => p ≠ 2)) u) =
        (sandwichErrorIntegralRat N m : ℝ) := by
    unfold sandwichErrorIntegralRat
    rw [← IPoly.integral_evalFrom (sandwichErrorIPoly N m) 0]
    apply intervalIntegral.integral_congr
    intro u _hu
    exact (sandwichErrorIPoly_eval N m u).symm
  unfold sandwichLowerFun
  rw [intervalIntegral.integral_sub]
  · rw [hmain, herror]
    unfold sandwichLowerRat
    norm_num
  · exact intervalIntegrable_phaseProduct (primeSetUpTo N)
  · exact ((continuous_id.pow m).mul
      (continuous_phaseProduct ((primeSetUpTo N).filter (fun p => p ≠ 2)))).intervalIntegrable 0 1

theorem geometric_telescope_finite (m n : ℕ) (u : ℝ) :
    (1 - u ^ 2) * ∑ k ∈ Finset.range n, u ^ (m + 2 * k) =
      u ^ m - u ^ (m + 2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have h1 :
          (1 - u ^ 2) * u ^ (m + 2 * n) =
            u ^ (m + 2 * n) - u ^ (m + 2 * n) * u ^ 2 := by
        ring
      rw [h1, ← pow_add]
      ring_nf

theorem telescope_sum_le (m : ℕ) (K : Finset ℕ) (u : ℝ)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - u ^ 2) * ∑ k ∈ K, u ^ (m + 2 * k) ≤ u ^ m := by
  by_cases hK : K = ∅
  · simp [hK, pow_nonneg hu0]
  · have ⟨M, hM⟩ := Finset.exists_max_image K id (Finset.nonempty_of_ne_empty hK)
    let n := M + 1
    have hK_sub : K ⊆ Finset.range n := by
      intro k hk
      simp only [Finset.mem_range]
      have h := hM.2 k hk
      simp only [id] at h
      exact Nat.lt_add_one_of_le h
    have h_sum_le :
        ∑ k ∈ K, u ^ (m + 2 * k) ≤
          ∑ k ∈ Finset.range n, u ^ (m + 2 * k) :=
      Finset.sum_le_sum_of_subset_of_nonneg hK_sub
        (fun _ _ _ => pow_nonneg hu0 _)
    have h_telescope := geometric_telescope_finite m n u
    have h_u2_le : u ^ 2 ≤ 1 := by
      calc
        u ^ 2 = u * u := sq u
        _ ≤ 1 * 1 := mul_le_mul hu1 hu1 hu0 (by linarith)
        _ = 1 := one_mul 1
    have h_1_sub_nonneg : 0 ≤ 1 - u ^ 2 := by linarith
    calc
      (1 - u ^ 2) * ∑ k ∈ K, u ^ (m + 2 * k)
          ≤ (1 - u ^ 2) * ∑ k ∈ Finset.range n, u ^ (m + 2 * k) :=
            mul_le_mul_of_nonneg_left h_sum_le h_1_sub_nonneg
      _ = u ^ m - u ^ (m + 2 * n) := h_telescope
      _ ≤ u ^ m := by linarith [pow_nonneg hu0 (m + 2 * n)]

theorem prime_gt_two_odd {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) : Odd p := by
  rcases Nat.Prime.eq_two_or_odd hp with hp_eq | hp_odd
  · omega
  · exact Nat.odd_iff.mpr hp_odd

theorem odd_ge_form {m p : ℕ} (hm : Odd m) (hp : Odd p) (hpm : m ≤ p) :
    ∃ k, p = m + 2 * k := by
  obtain ⟨a, ha⟩ := hm
  obtain ⟨b, hb⟩ := hp
  use b - a
  omega

theorem telescope_odd_sum_bound_from {m : ℕ} (hm : Odd m) (S : Finset ℕ)
    (hS : ∀ p ∈ S, Odd p ∧ m ≤ p)
    (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - u ^ 2) * ∑ p ∈ S, u ^ p ≤ u ^ m := by
  let f : ℕ → ℕ := fun p => (p - m) / 2
  have h_pow_eq : ∀ p ∈ S, u ^ p = u ^ (m + 2 * f p) := by
    intro p hp
    obtain ⟨hp_odd, hp_ge⟩ := hS p hp
    obtain ⟨k, hk⟩ := odd_ge_form hm hp_odd hp_ge
    have hf : f p = k := by
      change (p - m) / 2 = k
      omega
    have hp_form : p = m + 2 * f p := by rw [hf, hk]
    exact congrArg (u ^ ·) hp_form
  have h_f_inj : Set.InjOn f S := by
    intro p₁ hp₁ p₂ hp₂ hf_eq
    obtain ⟨hp₁_odd, hp₁_ge⟩ := hS p₁ hp₁
    obtain ⟨hp₂_odd, hp₂_ge⟩ := hS p₂ hp₂
    obtain ⟨k₁, hk₁⟩ := odd_ge_form hm hp₁_odd hp₁_ge
    obtain ⟨k₂, hk₂⟩ := odd_ge_form hm hp₂_odd hp₂_ge
    have hf₁ : f p₁ = k₁ := by
      change (p₁ - m) / 2 = k₁
      omega
    have hf₂ : f p₂ = k₂ := by
      change (p₂ - m) / 2 = k₂
      omega
    rw [hf₁, hf₂] at hf_eq
    omega
  have h_sum_eq : ∑ p ∈ S, u ^ p = ∑ k ∈ S.image f, u ^ (m + 2 * k) := by
    conv_lhs => rw [Finset.sum_congr rfl h_pow_eq]
    show ∑ p ∈ S, u ^ (m + 2 * f p) = ∑ k ∈ S.image f, u ^ (m + 2 * k)
    rw [Finset.sum_image h_f_inj]
  rw [h_sum_eq]
  exact telescope_sum_le m (S.image f) u hu0 hu1

theorem sandwichLowerFun_pointwise_of_tail_ge {N m : ℕ} (hm : Odd m) (hN : 2 ≤ N)
    (htail_ge : ∀ p, Nat.Prime p → N < p → m ≤ p)
    (S : Finset ℕ)
    (hbase : primeSetUpTo N ⊆ S) (hS_primes : ∀ p ∈ S, Nat.Prime p)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    sandwichLowerFun N m u ≤ phaseProduct S u := by
  let B := primeSetUpTo N
  let O := B.filter (fun p => p ≠ 2)
  let T := S \ B
  let R := phaseProduct O u
  have hu0 : 0 ≤ u := hu.1
  have hu1 : u ≤ 1 := hu.2
  have hsplit : phaseProduct S u = phaseProduct B u * phaseProduct T u := by
    unfold phaseProduct T B
    rw [← Finset.prod_union Finset.disjoint_sdiff]
    congr 1
    exact (Finset.union_sdiff_of_subset hbase).symm
  have hB2 : 2 ∈ B := by
    simp [B, truncationSet, hN, Nat.prime_two]
  have hB_eq : B = insert 2 O := by
    ext p
    by_cases hp : p = 2
    · subst hp
      simp [O, hB2]
    · simp [O, hp]
  have hP_eq : phaseProduct B u = (1 - u ^ 2) * R := by
    rw [hB_eq]
    unfold R O phaseProduct
    simp
  have hR_nonneg : 0 ≤ R := by
    unfold R
    exact phaseProduct_nonneg_on_Icc O hu
  have hmain : (1 - u ^ 2) * (1 - phaseProduct T u) ≤ u ^ m := by
    have h_weier : 1 - phaseProduct T u ≤ ∑ p ∈ T, u ^ p := by
      unfold phaseProduct
      simpa [sub_eq_add_neg] using
        (one_sub_prod_le_sum_one_sub T (fun q => 1 - u ^ q)
          (fun q _hq => one_sub_pow_nonneg_of_mem_Icc ⟨hu0, hu1⟩ q)
          (fun q _hq => one_sub_pow_le_one_of_mem_Icc ⟨hu0, hu1⟩ q))
    have h_tail : ∀ p ∈ T, Odd p ∧ m ≤ p := by
      intro p hp
      have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
      have hp_notB : p ∉ B := (Finset.mem_sdiff.mp hp).2
      have hp_prime : Nat.Prime p := hS_primes p hpS
      have hp_gt : N < p := by
        by_contra hle
        push Not at hle
        have hpB : p ∈ B := by
          simp [B, truncationSet, hp_prime, hp_prime.pos,
            Nat.lt_succ_of_le hle]
        exact hp_notB hpB
      have hp_odd : Odd p := prime_gt_two_odd hp_prime (lt_of_le_of_lt hN hp_gt)
      exact ⟨hp_odd, htail_ge p hp_prime hp_gt⟩
    have h_bound :
        (1 - u ^ 2) * ∑ p ∈ T, u ^ p ≤ u ^ m :=
      telescope_odd_sum_bound_from hm T h_tail u hu0 hu1
    have h_1_sub_u2_nonneg : 0 ≤ 1 - u ^ 2 := by
      have : u ^ 2 ≤ 1 := by
        exact pow_le_one₀ hu0 hu1
      linarith
    exact (mul_le_mul_of_nonneg_left h_weier h_1_sub_u2_nonneg).trans h_bound
  unfold sandwichLowerFun
  rw [hsplit, hP_eq]
  have hscalar : (1 - u ^ 2) - u ^ m ≤ (1 - u ^ 2) * phaseProduct T u := by
    nlinarith [hmain]
  calc (1 - u ^ 2) * R - u ^ m * R
      = ((1 - u ^ 2) - u ^ m) * R := by ring
    _ ≤ ((1 - u ^ 2) * phaseProduct T u) * R := by
      exact mul_le_mul_of_nonneg_right hscalar hR_nonneg
    _ = (1 - u ^ 2) * R * phaseProduct T u := by ring

theorem sandwichLowerFun_101_103_le_prime_truncation (M : ℕ)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    sandwichLowerFun 101 103 u ≤ phaseProduct (primeSetUpTo M) u := by
  let S := primeSetUpTo M ∪ primeSetUpTo 101
  have hpoint : sandwichLowerFun 101 103 u ≤ phaseProduct S u := by
    apply sandwichLowerFun_pointwise_of_tail_ge (N := 101) (m := 103) (by decide) (by norm_num)
    · intro p hp_prime hp_gt
      have hp_ge_102 : 102 ≤ p := Nat.succ_le_of_lt hp_gt
      rcases Nat.lt_or_eq_of_le hp_ge_102 with hp102 | hp102
      · exact Nat.succ_le_of_lt hp102
      · exfalso
        subst p
        exact (by decide : ¬ Nat.Prime 102) hp_prime
    · exact Finset.subset_union_right
    · intro p hp
      rcases Finset.mem_union.mp hp with hpM | hp101
      · simpa [primeSetUpTo, truncationSet] using (Finset.mem_filter.mp hpM).2.2
      · simpa [primeSetUpTo, truncationSet] using (Finset.mem_filter.mp hp101).2.2
    · exact hu
  exact hpoint.trans (phaseProduct_antitone Finset.subset_union_left hu)

theorem sandwichLowerFun_le_prime_truncation_of_tail_ge {N m : ℕ}
    (hm : Odd m) (hN : 2 ≤ N)
    (htail_ge : ∀ p, Nat.Prime p → N < p → m ≤ p)
    (M : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    sandwichLowerFun N m u ≤ phaseProduct (primeSetUpTo M) u := by
  let S := primeSetUpTo M ∪ primeSetUpTo N
  have hpoint : sandwichLowerFun N m u ≤ phaseProduct S u := by
    apply sandwichLowerFun_pointwise_of_tail_ge hm hN htail_ge
    · exact Finset.subset_union_right
    · intro p hp
      rcases Finset.mem_union.mp hp with hpM | hpN
      · simpa [primeSetUpTo, truncationSet] using (Finset.mem_filter.mp hpM).2.2
      · simpa [primeSetUpTo, truncationSet] using (Finset.mem_filter.mp hpN).2.2
    · exact hu
  exact hpoint.trans (phaseProduct_antitone Finset.subset_union_left hu)

theorem sandwichLowerRat_le_Lambda_of_tail_ge {N m : ℕ}
    (hm : Odd m) (hN : 2 ≤ N)
    (htail_ge : ∀ p, Nat.Prime p → N < p → m ≤ p) :
    (sandwichLowerRat N m : ℝ) ≤ Lambda := by
  rw [Lambda, directedPhaseIntegral]
  apply le_ciInf
  intro M
  have hf : IntervalIntegrable (fun u : ℝ => sandwichLowerFun N m u) volume 0 1 := by
    unfold sandwichLowerFun
    exact ((continuous_phaseProduct (primeSetUpTo N)).sub
      ((continuous_id.pow m).mul
        (continuous_phaseProduct ((primeSetUpTo N).filter (fun p => p ≠ 2)))))
      |>.intervalIntegrable 0 1
  have hle :
      (∫ u in (0 : ℝ)..1, sandwichLowerFun N m u) ≤
        phaseIntegral (primeSetUpTo M) := by
    unfold phaseIntegral
    exact intervalIntegral.integral_mono_on (by norm_num) hf
      (intervalIntegrable_phaseProduct (primeSetUpTo M))
      (fun u hu => sandwichLowerFun_le_prime_truncation_of_tail_ge hm hN htail_ge M hu)
  rw [integral_sandwichLowerFun_eq_rat] at hle
  exact hle

/-- The finite error integral used in the prime product-integral sandwich. -/
noncomputable def sandwichErrorIntegral (N m : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1,
    u ^ m * phaseProduct ((primeSetUpTo N).filter (fun p => p ≠ 2)) u

theorem sandwichErrorIntegral_eq_rat (N m : ℕ) :
    sandwichErrorIntegral N m = (sandwichErrorIntegralRat N m : ℝ) := by
  unfold sandwichErrorIntegral sandwichErrorIntegralRat
  rw [← IPoly.integral_evalFrom (sandwichErrorIPoly N m) 0]
  apply intervalIntegral.integral_congr
  intro u _hu
  exact (sandwichErrorIPoly_eval N m u).symm

theorem phaseIntegral_sub_sandwichErrorIntegral_eq_rat (N m : ℕ) :
    phaseIntegral (primeSetUpTo N) - sandwichErrorIntegral N m =
      (sandwichLowerRat N m : ℝ) := by
  rw [phaseIntegral_primeSetUpTo_eq_rat, sandwichErrorIntegral_eq_rat]
  unfold sandwichLowerRat
  norm_num

/--
Prime product-integral sandwich.

If `m` is odd and every prime after `N` is at least `m`, then the infinite prime
phase is trapped between the finite prime truncation and the same truncation
minus the finite odd-prime error integral.
-/
theorem prime_phase_sandwich {N m : ℕ}
    (hN : 2 ≤ N)
    (hm : Odd m)
    (htail_ge : ∀ p, Nat.Prime p → N < p → m ≤ p) :
    phaseIntegral (primeSetUpTo N) - sandwichErrorIntegral N m ≤ Lambda ∧
      Lambda ≤ phaseIntegral (primeSetUpTo N) := by
  constructor
  · rw [phaseIntegral_sub_sandwichErrorIntegral_eq_rat]
    exact sandwichLowerRat_le_Lambda_of_tail_ge hm hN htail_ge
  · exact Lambda_le_prime_truncation N

/--
The same sandwich in the exact rational polynomial certificate form.
-/
theorem prime_phase_rational_certificate {N m : ℕ}
    (hN : 2 ≤ N)
    (hm : Odd m)
    (htail_ge : ∀ p, Nat.Prime p → N < p → m ≤ p) :
    (sandwichLowerRat N m : ℝ) ≤ Lambda ∧
      Lambda ≤ (primePhaseIntegralRat N : ℝ) := by
  constructor
  · exact sandwichLowerRat_le_Lambda_of_tail_ge hm hN htail_ge
  · have hΛ : Lambda ≤ phaseIntegral (primeSetUpTo N) :=
      Lambda_le_prime_truncation N
    rw [phaseIntegral_primeSetUpTo_eq_rat] at hΛ
    exact hΛ

/-- `Finset.sort` does not kernel-reduce (well-founded merge sort), so factor
lists are pinned by exhibiting the sorted list and checking set equality,
`Nodup`, and sortedness by `decide`; `List.toFinset_sort` closes the gap. -/
theorem primeFactorsUpTo_eq_list {N : ℕ} {l : List ℕ}
    (hset : primeSetUpTo N = l.toFinset)
    (hnodup : l.Nodup) (hsorted : l.Pairwise (· ≤ ·)) :
    primeFactorsUpTo N = l := by
  unfold primeFactorsUpTo
  rw [hset]
  exact (List.toFinset_sort (r := (· ≤ ·)) hnodup).mpr hsorted

/-- Odd-prime analogue of `primeFactorsUpTo_eq_list`. -/
theorem oddPrimeFactorsUpTo_eq_list {N : ℕ} {l : List ℕ}
    (hset : (primeSetUpTo N).filter (fun p => p ≠ 2) = l.toFinset)
    (hnodup : l.Nodup) (hsorted : l.Pairwise (· ≤ ·)) :
    oddPrimeFactorsUpTo N = l := by
  unfold oddPrimeFactorsUpTo
  rw [hset]
  exact (List.toFinset_sort (r := (· ≤ ·)) hnodup).mpr hsorted

theorem primeFactorsUpTo_three : primeFactorsUpTo 3 = [2, 3] :=
  primeFactorsUpTo_eq_list (by decide) (by decide) (by decide)

theorem oddPrimeFactorsUpTo_three : oddPrimeFactorsUpTo 3 = [3] :=
  oddPrimeFactorsUpTo_eq_list (by decide) (by decide) (by decide)

theorem primePhaseIntegralRat_3_eq :
    primePhaseIntegralRat 3 = (7 : ℚ) / 12 := by
  norm_num [primePhaseIntegralRat, primePhaseIPoly, primeFactorsUpTo_three,
    IPoly.ofFactors, IPoly.mulOneMinus, IPoly.shift, IPoly.sub, IPoly.neg,
    IPoly.integralFrom, List.replicate_succ]

theorem sandwichErrorIntegralRat_3_5_eq :
    sandwichErrorIntegralRat 3 5 = (1 : ℚ) / 18 := by
  norm_num [sandwichErrorIntegralRat, sandwichErrorIPoly, oddPrimePhaseIPoly,
    oddPrimeFactorsUpTo_three, IPoly.ofFactors, IPoly.mulOneMinus, IPoly.shift,
    IPoly.sub, IPoly.neg, IPoly.integralFrom, List.replicate_succ]

theorem sandwichLowerRat_3_5_eq :
    sandwichLowerRat 3 5 = (19 : ℚ) / 36 := by
  unfold sandwichLowerRat
  rw [primePhaseIntegralRat_3_eq, sandwichErrorIntegralRat_3_5_eq]
  norm_num

theorem sandwichLowerRat_3_5_le_Lambda :
    (sandwichLowerRat 3 5 : ℝ) ≤ Lambda := by
  apply sandwichLowerRat_le_Lambda_of_tail_ge (N := 3) (m := 5) (by decide) (by norm_num)
  intro p hp_prime hp_gt
  have hp_ge4 : 4 ≤ p := Nat.succ_le_of_lt hp_gt
  rcases Nat.lt_or_eq_of_le hp_ge4 with hp4 | hp4
  · exact Nat.succ_le_of_lt hp4
  · exfalso
    subst p
    exact (by decide : ¬ Nat.Prime 4) hp_prime

/-- Elementary rational separation of the prime limit from one half. -/
theorem Lambda_gt_one_half :
    (1 : ℝ) / 2 < Lambda := by
  have hcert := sandwichLowerRat_3_5_le_Lambda
  rw [sandwichLowerRat_3_5_eq] at hcert
  norm_num at hcert
  have hgt : (1 : ℝ) / 2 < (19 : ℝ) / 36 := by norm_num
  exact hgt.trans_le hcert

theorem Lambda_elementary_interval_3_5 :
    (19 : ℝ) / 36 ≤ Lambda ∧ Lambda ≤ (7 : ℝ) / 12 := by
  constructor
  · have hcert := sandwichLowerRat_3_5_le_Lambda
    rw [sandwichLowerRat_3_5_eq] at hcert
    norm_num at hcert
    exact hcert
  · have hΛ : Lambda ≤ phaseIntegral (primeSetUpTo 3) :=
      Lambda_le_prime_truncation 3
    rw [phaseIntegral_primeSetUpTo_eq_rat, primePhaseIntegralRat_3_eq] at hΛ
    norm_num at hΛ
    exact hΛ

theorem primeFactorsUpTo_five : primeFactorsUpTo 5 = [2, 3, 5] :=
  primeFactorsUpTo_eq_list (by decide) (by decide) (by decide)

theorem oddPrimeFactorsUpTo_five : oddPrimeFactorsUpTo 5 = [3, 5] :=
  oddPrimeFactorsUpTo_eq_list (by decide) (by decide) (by decide)

theorem primePhaseIntegralRat_5_eq :
    primePhaseIntegralRat 5 = (445 : ℚ) / 792 := by
  norm_num [primePhaseIntegralRat, primePhaseIPoly, primeFactorsUpTo_five,
    IPoly.ofFactors, IPoly.mulOneMinus, IPoly.shift, IPoly.sub, IPoly.neg,
    IPoly.integralFrom, List.replicate_succ]

theorem sandwichLowerRat_5_7_eq :
    sandwichLowerRat 5 7 = (1015 : ℚ) / 1872 := by
  norm_num [sandwichLowerRat, primePhaseIntegralRat_5_eq,
    sandwichErrorIntegralRat, sandwichErrorIPoly, oddPrimePhaseIPoly,
    oddPrimeFactorsUpTo_five, IPoly.ofFactors, IPoly.mulOneMinus, IPoly.shift,
    IPoly.sub, IPoly.neg, IPoly.integralFrom, List.replicate_succ]

theorem sandwichLowerRat_5_7_le_Lambda :
    (sandwichLowerRat 5 7 : ℝ) ≤ Lambda := by
  apply sandwichLowerRat_le_Lambda_of_tail_ge (N := 5) (m := 7) (by decide) (by norm_num)
  intro p hp_prime hp_gt
  have hp_ge6 : 6 ≤ p := Nat.succ_le_of_lt hp_gt
  rcases Nat.lt_or_eq_of_le hp_ge6 with hp6 | hp6
  · exact Nat.succ_le_of_lt hp6
  · exfalso
    subst p
    exact (by decide : ¬ Nat.Prime 6) hp_prime

theorem Lambda_elementary_interval_5_7 :
    (1015 : ℝ) / 1872 ≤ Lambda ∧ Lambda ≤ (445 : ℝ) / 792 := by
  constructor
  · have hcert := sandwichLowerRat_5_7_le_Lambda
    rw [sandwichLowerRat_5_7_eq] at hcert
    norm_num at hcert
    exact hcert
  · have hΛ : Lambda ≤ phaseIntegral (primeSetUpTo 5) :=
      Lambda_le_prime_truncation 5
    rw [phaseIntegral_primeSetUpTo_eq_rat, primePhaseIntegralRat_5_eq] at hΛ
    norm_num at hΛ
    exact hΛ

theorem primeFactorsUpTo_seven : primeFactorsUpTo 7 = [2, 3, 5, 7] :=
  primeFactorsUpTo_eq_list (by decide) (by decide) (by decide)

theorem oddPrimeFactorsUpTo_seven : oddPrimeFactorsUpTo 7 = [3, 5, 7] :=
  oddPrimeFactorsUpTo_eq_list (by decide) (by decide) (by decide)

theorem primePhaseIntegralRat_7_eq :
    primePhaseIntegralRat 7 = (133 : ℚ) / 240 := by
  norm_num [primePhaseIntegralRat, primePhaseIPoly, primeFactorsUpTo_seven,
    IPoly.ofFactors, IPoly.mulOneMinus, IPoly.shift, IPoly.sub, IPoly.neg,
    IPoly.integralFrom, List.replicate_succ]

theorem sandwichLowerRat_7_11_eq :
    sandwichLowerRat 7 11 = (4212299 : ℚ) / 7674480 := by
  norm_num [sandwichLowerRat, primePhaseIntegralRat_7_eq,
    sandwichErrorIntegralRat, sandwichErrorIPoly, oddPrimePhaseIPoly,
    oddPrimeFactorsUpTo_seven, IPoly.ofFactors, IPoly.mulOneMinus, IPoly.shift,
    IPoly.sub, IPoly.neg, IPoly.integralFrom, List.replicate_succ]

theorem sandwichLowerRat_7_11_le_Lambda :
    (sandwichLowerRat 7 11 : ℝ) ≤ Lambda := by
  apply sandwichLowerRat_le_Lambda_of_tail_ge (N := 7) (m := 11) (by decide) (by norm_num)
  intro p hp_prime hp_gt
  have hp_ge8 : 8 ≤ p := Nat.succ_le_of_lt hp_gt
  rcases Nat.lt_or_eq_of_le hp_ge8 with hp8 | hp8
  · have hp_ge9 : 9 ≤ p := Nat.succ_le_of_lt hp8
    rcases Nat.lt_or_eq_of_le hp_ge9 with hp9 | hp9
    · have hp_ge10 : 10 ≤ p := Nat.succ_le_of_lt hp9
      rcases Nat.lt_or_eq_of_le hp_ge10 with hp10 | hp10
      · exact Nat.succ_le_of_lt hp10
      · exfalso
        subst p
        exact (by decide : ¬ Nat.Prime 10) hp_prime
    · exfalso
      subst p
      exact (by decide : ¬ Nat.Prime 9) hp_prime
  · exfalso
    subst p
    exact (by decide : ¬ Nat.Prime 8) hp_prime

theorem Lambda_elementary_interval_7_11 :
    (4212299 : ℝ) / 7674480 ≤ Lambda ∧ Lambda ≤ (133 : ℝ) / 240 := by
  constructor
  · have hcert := sandwichLowerRat_7_11_le_Lambda
    rw [sandwichLowerRat_7_11_eq] at hcert
    norm_num at hcert
    exact hcert
  · have hΛ : Lambda ≤ phaseIntegral (primeSetUpTo 7) :=
      Lambda_le_prime_truncation 7
    rw [phaseIntegral_primeSetUpTo_eq_rat, primePhaseIntegralRat_7_eq] at hΛ
    norm_num at hΛ
    exact hΛ

theorem sandwichLowerRat_101_103_le_Lambda :
    (sandwichLowerRat 101 103 : ℝ) ≤ Lambda := by
  apply sandwichLowerRat_le_Lambda_of_tail_ge (N := 101) (m := 103) (by decide) (by norm_num)
  intro p hp_prime hp_gt
  have hp_ge_102 : 102 ≤ p := Nat.succ_le_of_lt hp_gt
  rcases Nat.lt_or_eq_of_le hp_ge_102 with hp102 | hp102
  · exact Nat.succ_le_of_lt hp102
  · exfalso
    subst p
    exact (by decide : ¬ Nat.Prime 102) hp_prime

theorem primeFactorsUpTo_101 : primeFactorsUpTo 101 =
    [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
     67, 71, 73, 79, 83, 89, 97, 101] :=
  primeFactorsUpTo_eq_list (by decide) (by decide) (by decide)

theorem oddPrimeFactorsUpTo_101 : oddPrimeFactorsUpTo 101 =
    [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
     67, 71, 73, 79, 83, 89, 97, 101] :=
  oddPrimeFactorsUpTo_eq_list (by decide) (by decide) (by decide)

set_option maxHeartbeats 2000000 in
/-- Coefficient list of `∏_{p ≤ 101 prime} (1 − x^p)` (degree 1161),
kernel-verified against `IPoly.ofFactors` in `primeCoeffs101_eq`. -/
def primeCoeffs101 : IPoly :=
  [1, 0, -1, -1, 0, 0, 0, 0, 1, 1, 0, -1, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0,
    -1, 1, 1, 0, -1, 0, -1, 0, -1, 1, 1, 1, -1, 1, -1, -1, -1, 2, 0, 1, -1,
    1, 0, 0, -3, 2, 1, 1, -2, 1, -2, 1, -2, 1, 0, 2, -3, 3, -1, 0, -2, 4,
    -1, 2, -4, 1, -1, 3, -5, 4, -1, 2, -3, 4, -4, 3, -5, 3, -1, 4, -8, 6,
    -1, 2, -7, 6, -4, 8, -6, 3, -4, 6, -10, 8, -4, 5, -6, 10, -10, 7, -9, 7,
    -5, 9, -14, 12, -6, 6, -12, 13, -11, 13, -12, 9, -9, 13, -19, 18, -9, 8,
    -16, 19, -15, 17, -18, 13, -12, 20, -27, 20, -15, 15, -19, 24, -25, 23,
    -21, 21, -19, 24, -35, 31, -18, 19, -29, 34, -31, 31, -32, 26, -24, 36,
    -44, 38, -29, 26, -38, 45, -42, 42, -40, 35, -34, 45, -59, 51, -35, 39,
    -50, 56, -56, 54, -51, 47, -47, 59, -72, 68, -50, 45, -65, 76, -69, 66,
    -70, 62, -57, 79, -95, 80, -63, 65, -80, 91, -90, 88, -85, 78, -79, 97,
    -114, 105, -79, 80, -104, 114, -112, 109, -106, 98, -100, 121, -138,
    129, -103, 100, -127, 144, -139, 131, -131, 125, -119, 147, -174, 155,
    -124, 129, -158, 171, -166, 165, -159, 145, -154, 182, -200, 190, -157,
    153, -188, 208, -202, 193, -191, 182, -183, 217, -243, 223, -186, 188,
    -223, 246, -241, 230, -227, 220, -220, 252, -287, 265, -217, 223, -268,
    287, -280, 275, -268, 254, -261, 302, -327, 303, -265, 263, -305, 339,
    -329, 313, -309, 300, -305, 342, -380, 358, -299, 306, -361, 384, -375,
    361, -355, 346, -349, 395, -433, 403, -350, 351, -408, 441, -422, 410,
    -407, 391, -399, 451, -488, 450, -397, 404, -454, 493, -484, 458, -452,
    449, -453, 497, -541, 512, -442, 443, -518, 552, -528, 513, -510, 495,
    -501, 556, -598, 558, -491, 500, -569, 605, -586, 563, -558, 548, -551,
    609, -654, 609, -542, 549, -620, 661, -637, 612, -605, 595, -609, 658,
    -700, 669, -589, 588, -674, 716, -681, 653, -659, 647, -644, 711, -759,
    705, -628, 640, -721, 756, -728, 703, -694, 688, -698, 748, -797, 752,
    -666, 676, -761, 802, -769, 735, -735, 727, -731, 787, -830, 787, -702,
    704, -799, 843, -795, 762, -769, 760, -756, 812, -868, 813, -718, 737,
    -831, 859, -819, 790, -786, 777, -784, 837, -879, 830, -745, 750, -839,
    884, -833, 791, -801, 799, -792, 841, -894, 841, -744, 756, -852, 887,
    -833, 791, -806, 804, -790, 839, -892, 836, -737, 752, -853, 878, -817,
    790, -797, 786, -784, 829, -870, 817, -728, 739, -828, 862, -804, 755,
    -773, 778, -757, 793, -845, 795, -697, 706, -807, 833, -758, 721, -746,
    740, -718, 759, -804, 750, -657, 670, -765, 782, -710, 676, -699, 695,
    -672, 706, -748, 694, -609, 619, -704, 726, -653, 611, -637, 645, -617,
    631, -678, 640, -540, 548, -647, 657, -572, 538, -578, 576, -533, 561,
    -604, 552, -469, 480, -568, 572, -487, 461, -495, 493, -460, 470, -507,
    471, -388, 396, -476, 481, -399, 362, -404, 414, -367, 367, -410, 380,
    -295, 299, -385, 384, -289, 260, -317, 320, -260, 264, -310, 274, -192,
    208, -284, 267, -183, 163, -210, 216, -163, 155, -190, 166, -99, 102,
    -169, 162, -72, 47, -107, 116, -55, 34, -77, 65, 14, -6, -66, 46, 46,
    -66, -6, 14, 65, -77, 34, -55, 116, -107, 47, -72, 162, -169, 102, -99,
    166, -190, 155, -163, 216, -210, 163, -183, 267, -284, 208, -192, 274,
    -310, 264, -260, 320, -317, 260, -289, 384, -385, 299, -295, 380, -410,
    367, -367, 414, -404, 362, -399, 481, -476, 396, -388, 471, -507, 470,
    -460, 493, -495, 461, -487, 572, -568, 480, -469, 552, -604, 561, -533,
    576, -578, 538, -572, 657, -647, 548, -540, 640, -678, 631, -617, 645,
    -637, 611, -653, 726, -704, 619, -609, 694, -748, 706, -672, 695, -699,
    676, -710, 782, -765, 670, -657, 750, -804, 759, -718, 740, -746, 721,
    -758, 833, -807, 706, -697, 795, -845, 793, -757, 778, -773, 755, -804,
    862, -828, 739, -728, 817, -870, 829, -784, 786, -797, 790, -817, 878,
    -853, 752, -737, 836, -892, 839, -790, 804, -806, 791, -833, 887, -852,
    756, -744, 841, -894, 841, -792, 799, -801, 791, -833, 884, -839, 750,
    -745, 830, -879, 837, -784, 777, -786, 790, -819, 859, -831, 737, -718,
    813, -868, 812, -756, 760, -769, 762, -795, 843, -799, 704, -702, 787,
    -830, 787, -731, 727, -735, 735, -769, 802, -761, 676, -666, 752, -797,
    748, -698, 688, -694, 703, -728, 756, -721, 640, -628, 705, -759, 711,
    -644, 647, -659, 653, -681, 716, -674, 588, -589, 669, -700, 658, -609,
    595, -605, 612, -637, 661, -620, 549, -542, 609, -654, 609, -551, 548,
    -558, 563, -586, 605, -569, 500, -491, 558, -598, 556, -501, 495, -510,
    513, -528, 552, -518, 443, -442, 512, -541, 497, -453, 449, -452, 458,
    -484, 493, -454, 404, -397, 450, -488, 451, -399, 391, -407, 410, -422,
    441, -408, 351, -350, 403, -433, 395, -349, 346, -355, 361, -375, 384,
    -361, 306, -299, 358, -380, 342, -305, 300, -309, 313, -329, 339, -305,
    263, -265, 303, -327, 302, -261, 254, -268, 275, -280, 287, -268, 223,
    -217, 265, -287, 252, -220, 220, -227, 230, -241, 246, -223, 188, -186,
    223, -243, 217, -183, 182, -191, 193, -202, 208, -188, 153, -157, 190,
    -200, 182, -154, 145, -159, 165, -166, 171, -158, 129, -124, 155, -174,
    147, -119, 125, -131, 131, -139, 144, -127, 100, -103, 129, -138, 121,
    -100, 98, -106, 109, -112, 114, -104, 80, -79, 105, -114, 97, -79, 78,
    -85, 88, -90, 91, -80, 65, -63, 80, -95, 79, -57, 62, -70, 66, -69, 76,
    -65, 45, -50, 68, -72, 59, -47, 47, -51, 54, -56, 56, -50, 39, -35, 51,
    -59, 45, -34, 35, -40, 42, -42, 45, -38, 26, -29, 38, -44, 36, -24, 26,
    -32, 31, -31, 34, -29, 19, -18, 31, -35, 24, -19, 21, -21, 23, -25, 24,
    -19, 15, -15, 20, -27, 20, -12, 13, -18, 17, -15, 19, -16, 8, -9, 18,
    -19, 13, -9, 9, -12, 13, -11, 13, -12, 6, -6, 12, -14, 9, -5, 7, -9, 7,
    -10, 10, -6, 5, -4, 8, -10, 6, -4, 3, -6, 8, -4, 6, -7, 2, -1, 6, -8, 4,
    -1, 3, -5, 3, -4, 4, -3, 2, -1, 4, -5, 3, -1, 1, -4, 2, -1, 4, -2, 0,
    -1, 3, -3, 2, 0, 1, -2, 1, -2, 1, -2, 1, 1, 2, -3, 0, 0, 1, -1, 1, 0, 2,
    -1, -1, -1, 1, -1, 1, 1, 1, -1, 0, -1, 0, -1, 0, 1, 1, -1, 0, 0, 0, -1,
    0, 0, 1, 0, 0, 0, 0, -1, 0, 1, 1, 0, 0, 0, 0, -1, -1, 0, 1]

set_option maxHeartbeats 2000000 in
/-- Coefficient list of the odd-prime product (degree 1159),
kernel-verified in `oddPrimeCoeffs101_eq`. -/
def oddPrimeCoeffs101 : IPoly :=
  [1, 0, 0, -1, 0, -1, 0, -1, 1, 0, 1, -1, 1, -1, 1, -1, 2, -1, 2, -2, 2,
    -2, 2, -3, 3, -2, 3, -3, 3, -4, 3, -5, 4, -4, 5, -5, 6, -6, 5, -7, 7,
    -7, 8, -8, 9, -8, 9, -11, 11, -10, 12, -12, 13, -14, 14, -16, 15, -16,
    17, -19, 20, -20, 20, -22, 24, -23, 26, -27, 27, -28, 30, -33, 34, -34,
    36, -37, 40, -41, 43, -46, 46, -47, 50, -55, 56, -56, 58, -63, 64, -67,
    72, -73, 75, -77, 81, -87, 89, -91, 94, -97, 104, -107, 111, -116, 118,
    -121, 127, -135, 139, -141, 145, -153, 158, -164, 171, -176, 180, -185,
    193, -204, 211, -213, 219, -229, 238, -244, 255, -262, 268, -274, 288,
    -301, 308, -316, 323, -335, 347, -360, 370, -381, 391, -400, 415, -435,
    446, -453, 465, -482, 499, -513, 530, -545, 556, -569, 592, -613, 630,
    -642, 656, -680, 701, -722, 743, -762, 778, -796, 823, -855, 874, -890,
    913, -940, 969, -996, 1023, -1047, 1070, -1094, 1129, -1166, 1197,
    -1216, 1242, -1281, 1318, -1350, 1384, -1420, 1446, -1477, 1525, -1572,
    1605, -1635, 1670, -1715, 1761, -1805, 1849, -1890, 1927, -1969, 2024,
    -2083, 2129, -2162, 2209, -2266, 2323, -2378, 2432, -2484, 2530, -2584,
    2651, -2722, 2780, -2825, 2880, -2952, 3024, -3091, 3155, -3222, 3280,
    -3341, 3427, -3515, 3582, -3639, 3711, -3797, 3882, -3963, 4047, -4122,
    4192, -4276, 4374, -4476, 4564, -4633, 4717, -4821, 4925, -5023, 5118,
    -5214, 5300, -5397, 5517, -5640, 5740, -5826, 5928, -6049, 6174, -6290,
    6404, -6517, 6624, -6737, 6876, -7024, 7141, -7241, 7364, -7509, 7651,
    -7789, 7926, -8057, 8180, -8318, 8482, -8645, 8785, -8910, 9048, -9215,
    9387, -9544, 9700, -9853, 10000, -10158, 10342, -10538, 10700, -10837,
    11006, -11198, 11390, -11573, 11751, -11928, 12097, -12277, 12492,
    -12710, 12895, -13060, 13246, -13468, 13687, -13890, 14097, -14297,
    14488, -14696, 14939, -15184, 15389, -15581, 15793, -16035, 16286,
    -16519, 16744, -16971, 17193, -17424, 17690, -17965, 18202, -18407,
    18645, -18925, 19197, -19453, 19710, -19963, 20205, -20464, 20761,
    -21062, 21319, -21553, 21819, -22122, 22424, -22708, 22987, -23266,
    23535, -23817, 24144, -24471, 24753, -25013, 25302, -25633, 25963,
    -26270, 26575, -26875, 27170, -27484, 27828, -28184, 28497, -28773,
    29085, -29447, 29801, -30128, 30454, -30787, 31101, -31431, 31812,
    -32190, 32517, -32818, 33157, -33539, 33913, -34267, 34616, -34961,
    35304, -35659, 36052, -36456, 36804, -37122, 37480, -37883, 38282,
    -38652, 39017, -39387, 39744, -40118, 40531, -40948, 41318, -41650,
    42022, -42449, 42865, -43244, 43627, -44013, 44387, -44769, 45199,
    -45637, 46012, -46355, 46749, -47186, 47608, -48005, 48398, -48791,
    49175, -49575, 50012, -50454, 50842, -51199, 51592, -52038, 52476,
    -52871, 53267, -53672, 54066, -54464, 54907, -55358, 55748, -56102,
    56504, -56954, 57391, -57787, 58182, -58593, 58986, -59383, 59825,
    -60275, 60661, -61012, 61413, -61865, 62291, -62682, 63081, -63479,
    63867, -64263, 64696, -65133, 65513, -65861, 66252, -66689, 67114,
    -67493, 67869, -68266, 68647, -69023, 69440, -69868, 70235, -70565,
    70941, -71372, 71774, -72130, 72495, -72876, 73235, -73594, 73994,
    -74398, 74744, -75055, 75414, -75820, 76196, -76530, 76872, -77229,
    77567, -77901, 78273, -78649, 78967, -79258, 79586, -79962, 80312,
    -80615, 80923, -81252, 81568, -81869, 82199, -82547, 82839, -83087,
    83387, -83734, 84044, -84306, 84582, -84884, 85158, -85417, 85719,
    -86021, 86271, -86490, 86751, -87058, 87323, -87545, 87784, -88040,
    88277, -88500, 88747, -89007, 89218, -89395, 89614, -89871, 90095,
    -90270, 90457, -90674, 90871, -91041, 91238, -91451, 91618, -91746,
    91917, -92131, 92301, -92420, 92561, -92737, 92881, -92997, 93145,
    -93307, 93419, -93499, 93627, -93783, 93894, -93966, 94057, -94176,
    94273, -94339, 94428, -94529, 94594, -94628, 94696, -94797, 94858,
    -94869, 94905, -94976, 95021, -95031, 95055, -95108, 95120, -95094,
    95114, -95160, 95160, -95114, 95094, -95120, 95108, -95055, 95031,
    -95021, 94976, -94905, 94869, -94858, 94797, -94696, 94628, -94594,
    94529, -94428, 94339, -94273, 94176, -94057, 93966, -93894, 93783,
    -93627, 93499, -93419, 93307, -93145, 92997, -92881, 92737, -92561,
    92420, -92301, 92131, -91917, 91746, -91618, 91451, -91238, 91041,
    -90871, 90674, -90457, 90270, -90095, 89871, -89614, 89395, -89218,
    89007, -88747, 88500, -88277, 88040, -87784, 87545, -87323, 87058,
    -86751, 86490, -86271, 86021, -85719, 85417, -85158, 84884, -84582,
    84306, -84044, 83734, -83387, 83087, -82839, 82547, -82199, 81869,
    -81568, 81252, -80923, 80615, -80312, 79962, -79586, 79258, -78967,
    78649, -78273, 77901, -77567, 77229, -76872, 76530, -76196, 75820,
    -75414, 75055, -74744, 74398, -73994, 73594, -73235, 72876, -72495,
    72130, -71774, 71372, -70941, 70565, -70235, 69868, -69440, 69023,
    -68647, 68266, -67869, 67493, -67114, 66689, -66252, 65861, -65513,
    65133, -64696, 64263, -63867, 63479, -63081, 62682, -62291, 61865,
    -61413, 61012, -60661, 60275, -59825, 59383, -58986, 58593, -58182,
    57787, -57391, 56954, -56504, 56102, -55748, 55358, -54907, 54464,
    -54066, 53672, -53267, 52871, -52476, 52038, -51592, 51199, -50842,
    50454, -50012, 49575, -49175, 48791, -48398, 48005, -47608, 47186,
    -46749, 46355, -46012, 45637, -45199, 44769, -44387, 44013, -43627,
    43244, -42865, 42449, -42022, 41650, -41318, 40948, -40531, 40118,
    -39744, 39387, -39017, 38652, -38282, 37883, -37480, 37122, -36804,
    36456, -36052, 35659, -35304, 34961, -34616, 34267, -33913, 33539,
    -33157, 32818, -32517, 32190, -31812, 31431, -31101, 30787, -30454,
    30128, -29801, 29447, -29085, 28773, -28497, 28184, -27828, 27484,
    -27170, 26875, -26575, 26270, -25963, 25633, -25302, 25013, -24753,
    24471, -24144, 23817, -23535, 23266, -22987, 22708, -22424, 22122,
    -21819, 21553, -21319, 21062, -20761, 20464, -20205, 19963, -19710,
    19453, -19197, 18925, -18645, 18407, -18202, 17965, -17690, 17424,
    -17193, 16971, -16744, 16519, -16286, 16035, -15793, 15581, -15389,
    15184, -14939, 14696, -14488, 14297, -14097, 13890, -13687, 13468,
    -13246, 13060, -12895, 12710, -12492, 12277, -12097, 11928, -11751,
    11573, -11390, 11198, -11006, 10837, -10700, 10538, -10342, 10158,
    -10000, 9853, -9700, 9544, -9387, 9215, -9048, 8910, -8785, 8645, -8482,
    8318, -8180, 8057, -7926, 7789, -7651, 7509, -7364, 7241, -7141, 7024,
    -6876, 6737, -6624, 6517, -6404, 6290, -6174, 6049, -5928, 5826, -5740,
    5640, -5517, 5397, -5300, 5214, -5118, 5023, -4925, 4821, -4717, 4633,
    -4564, 4476, -4374, 4276, -4192, 4122, -4047, 3963, -3882, 3797, -3711,
    3639, -3582, 3515, -3427, 3341, -3280, 3222, -3155, 3091, -3024, 2952,
    -2880, 2825, -2780, 2722, -2651, 2584, -2530, 2484, -2432, 2378, -2323,
    2266, -2209, 2162, -2129, 2083, -2024, 1969, -1927, 1890, -1849, 1805,
    -1761, 1715, -1670, 1635, -1605, 1572, -1525, 1477, -1446, 1420, -1384,
    1350, -1318, 1281, -1242, 1216, -1197, 1166, -1129, 1094, -1070, 1047,
    -1023, 996, -969, 940, -913, 890, -874, 855, -823, 796, -778, 762, -743,
    722, -701, 680, -656, 642, -630, 613, -592, 569, -556, 545, -530, 513,
    -499, 482, -465, 453, -446, 435, -415, 400, -391, 381, -370, 360, -347,
    335, -323, 316, -308, 301, -288, 274, -268, 262, -255, 244, -238, 229,
    -219, 213, -211, 204, -193, 185, -180, 176, -171, 164, -158, 153, -145,
    141, -139, 135, -127, 121, -118, 116, -111, 107, -104, 97, -94, 91, -89,
    87, -81, 77, -75, 73, -72, 67, -64, 63, -58, 56, -56, 55, -50, 47, -46,
    46, -43, 41, -40, 37, -36, 34, -34, 33, -30, 28, -27, 27, -26, 23, -24,
    22, -20, 20, -20, 19, -17, 16, -15, 16, -14, 14, -13, 12, -12, 10, -11,
    11, -9, 8, -9, 8, -8, 7, -7, 7, -5, 6, -6, 5, -5, 4, -4, 5, -3, 4, -3,
    3, -3, 2, -3, 3, -2, 2, -2, 2, -2, 1, -2, 1, -1, 1, -1, 1, -1, 0, -1, 1,
    0, 1, 0, 1, 0, 0, -1]

set_option maxHeartbeats 4000000 in
theorem primeCoeffs101_eq :
    IPoly.ofFactors
      [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
       67, 71, 73, 79, 83, 89, 97, 101] = primeCoeffs101 := by
  decide

set_option maxHeartbeats 4000000 in
theorem oddPrimeCoeffs101_eq :
    IPoly.ofFactors
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61,
       67, 71, 73, 79, 83, 89, 97, 101] = oddPrimeCoeffs101 := by
  decide

/-- `ℚ`-level analogue of `IPoly.evalFrom_shift_add`. -/
theorem IPoly.integralFrom_shift (m : ℕ) (p : IPoly) (k : ℕ) :
    IPoly.integralFrom (IPoly.shift m p) k = IPoly.integralFrom p (k + m) := by
  induction m generalizing k with
  | zero => simp [IPoly.shift]
  | succ m ih =>
      change IPoly.integralFrom (0 :: (List.replicate m 0 ++ p)) k = _
      simp only [IPoly.integralFrom, Int.cast_zero, zero_div, zero_add]
      change IPoly.integralFrom (IPoly.shift m p) (k + 1) = _
      rw [ih (k + 1)]
      congr 1
      omega

set_option maxHeartbeats 0 in
theorem primeCoeffs101_integral_lt :
    IPoly.integralFrom primeCoeffs101 0 < (55065304 : ℚ) / 100000000 := by
  norm_num [primeCoeffs101, IPoly.integralFrom]

set_option maxHeartbeats 0 in
theorem sandwich101_value_gt :
    (55065295 : ℚ) / 100000000 <
      IPoly.integralFrom primeCoeffs101 0 -
        IPoly.integralFrom oddPrimeCoeffs101 103 := by
  norm_num [primeCoeffs101, oddPrimeCoeffs101, IPoly.integralFrom]

theorem primePhaseIntegralRat_101_lt :
    primePhaseIntegralRat 101 < (55065304 : ℚ) / 100000000 := by
  unfold primePhaseIntegralRat primePhaseIPoly
  rw [primeFactorsUpTo_101, primeCoeffs101_eq]
  exact primeCoeffs101_integral_lt

theorem sandwichLowerRat_101_103_gt :
    (55065295 : ℚ) / 100000000 < sandwichLowerRat 101 103 := by
  unfold sandwichLowerRat primePhaseIntegralRat primePhaseIPoly
    sandwichErrorIntegralRat sandwichErrorIPoly oddPrimePhaseIPoly
  rw [primeFactorsUpTo_101, oddPrimeFactorsUpTo_101, primeCoeffs101_eq,
    oddPrimeCoeffs101_eq, IPoly.integralFrom_shift]
  simp only [Nat.zero_add]
  exact sandwich101_value_gt

theorem Lambda_gt_55065295_div_1e8 :
    (55065295 : ℝ) / 100000000 < Lambda := by
  have hrat : ((55065295 : ℚ) / 100000000 : ℝ) <
      (sandwichLowerRat 101 103 : ℝ) := by
    exact_mod_cast sandwichLowerRat_101_103_gt
  norm_num at hrat ⊢
  exact hrat.trans_le sandwichLowerRat_101_103_le_Lambda

/-- Certified upper side of the `N = 101` computation. -/
theorem Lambda_lt_55065304_div_1e8 :
    Lambda < (55065304 : ℝ) / 100000000 := by
  have hΛ : Lambda ≤ phaseIntegral (primeSetUpTo 101) :=
    Lambda_le_prime_truncation 101
  rw [phaseIntegral_primeSetUpTo_eq_rat] at hΛ
  have hrat : (primePhaseIntegralRat 101 : ℝ) <
      ((55065304 : ℚ) / 100000000 : ℝ) := by
    exact_mod_cast primePhaseIntegralRat_101_lt
  norm_num at hrat ⊢
  exact lt_of_le_of_lt hΛ hrat

theorem Lambda_bounds_101 :
    (55065295 : ℝ) / 100000000 < Lambda ∧
      Lambda < (55065304 : ℝ) / 100000000 :=
  ⟨Lambda_gt_55065295_div_1e8, Lambda_lt_55065304_div_1e8⟩

end ProductInvariants.Certified
