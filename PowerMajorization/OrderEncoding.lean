import PowerMajorization.OrderDescending
import PowerMajorization.ClosurePower

noncomputable section
namespace PowerMajorization
open Real
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {d : ℕ} [NeZero d]

theorem uniform_tensor (ι : Type) [Fintype ι] [Nonempty ι] (n : ℕ) :
    tensorPow (uniform ι) n = uniform (Fin n → ι) := by
  have he : (tensorPow (uniform ι) n).val = (uniform (Fin n → ι)).val := by
    funext w
    simp [tensorPow,uniform]
  generalize tensorPow (uniform ι) n = p, uniform (Fin n → ι) = q at he ⊢
  cases p
  cases q
  congr

theorem majorizes_copies (x y : ProbVec d) (n : ℕ) :
    Majorizes (tensorPow x n) (tensorPow y n) ↔
      Converts (copies (encode y) n) (copies (encode x) n) := by
  simp only [copies,encode,uniform_tensor,majorizes_uniform]

theorem encode_avg (x : ProbVec d) (f : ℝ → ℝ) :
    avg (law (encode x)) f =
      (d:ℝ)⁻¹ * ∑ i, if 0 < x i then f (log d + log (x i)) else 0 := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  rw [avg_law,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [encode,uniform,Fintype.card_fin,inv_pos.mpr hd,true_and,div_inv_eq_mul]
  split
  next h => rw [mul_comm (x i),log_mul hd.ne' h.ne']
  next => rw [mul_zero]

theorem encode_moment (x : ProbVec d) (s : ℝ) :
    moment (law (encode x)) s = ((d:ℝ)⁻¹ * (d:ℝ)^s) * powerSum x s := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  rw [moment,encode_avg,powerSum,mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  split
  next h => rw [Real.rpow_def_of_pos hd,Real.rpow_def_of_pos h,← exp_add,mul_comm s,add_mul]
  next => rw [mul_zero]

theorem encode_zero (x : ProbVec d) :
    moment (law (encode x)) 0 = (d:ℝ)⁻¹ * supportCount x := by
  rw [encode_moment,powerSum_at_zero,Real.rpow_zero,mul_one]

theorem encode_one (x : ProbVec d) : moment (law (encode x)) 1 = 1 := by
  rw [encode_moment,powerSum_at_one,Real.rpow_one,inv_mul_cancel₀ (by exact_mod_cast NeZero.ne d),mul_one]

theorem encode_slope_zero (x : ProbVec d) :
    slope (law (encode x)) 0 = (d:ℝ)⁻¹ * ((supportCount x:ℝ) * log d + logSum x) := by
  rw [slope,encode_avg,← powerSum_at_zero,powerSum,logSum,Finset.sum_mul,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split
  · simp
  next h => simp [le_antisymm (not_lt.mp h) (x.nonneg i)]

theorem encode_slope_one (x : ProbVec d) :
    slope (law (encode x)) 1 = log d - entropy x := by
  rw [slope,encode_avg,entropy,sub_neg_eq_add]
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have e : log d = ∑ i, x i * log d := by rw [← Finset.sum_mul,x.total,one_mul]
  conv_rhs => lhs; rw [e]
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  split
  next h =>
    rw [one_mul,exp_add,exp_log hd,exp_log h]
    field_simp
  next h => simp [le_antisymm (not_lt.mp h) (x.nonneg i)]

theorem encode_ne_zero (x : ProbVec d) : law (encode x) ≠ 0 := by
  intro e
  have h := encode_one x
  simp [e,moment] at h

end PowerMajorization
