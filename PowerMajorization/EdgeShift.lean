import PowerMajorization.EdgeProbe
import PowerMajorization.AtomLaws

noncomputable section
namespace PowerMajorization
open Module Finset Real

variable {μ ν : Atoms} {m : ℝ}

def edgeSeed (m : ℝ) (t : ℝ) := max (exp t - exp m) 0

private theorem put_factor (v z u : ℝ) :
    exp v * max (exp z - exp u) 0 = max (exp (v+z) - exp (v+u)) 0 := by
  rw [mul_max_of_nonneg _ _ (exp_pos _).le,mul_zero,mul_sub,exp_add,exp_add]

private theorem put_move (μ : Atoms) (v z : ℝ) :
    exp v * put μ z = avg μ (fun u => max (exp (v+z) - exp (v+u)) 0) := by
  rw [put,avg,avg,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm,put_factor]

theorem edge_put_pow (b : Bottom μ m) (n : ℕ) (z : ℝ) :
    exp (n*m-m) * (edgeStep μ m ^ n) (edgeSeed m) (m+z) = put (μ^n) (n*m+z) := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero,one_apply_eq_self,edgeSeed,put_factor,pow_zero,put,avg_one]
    simp only [Nat.cast_zero,zero_mul,zero_sub,zero_add,neg_add_cancel,neg_add_cancel_left]
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,edgeStep_apply b,pow_succ',put,avg_mul,avg,avg,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_left_comm,← mul_assoc (exp _) (exp _),← exp_add,
      show ((n.succ : ℝ)*m-m)+(u-m)=u+(n*m-m) by push_cast; ring,exp_add,mul_assoc (exp u),
      show m+z-(u-m)=m+(z-(u-m)) by ring,ih,put_move,
      show u + (n*m + (z-(u-m))) = (n.succ : ℝ) * m + z by push_cast; ring]

theorem edge_put (b : Bottom μ m) : edgeStep μ m (edgeSeed m) = put μ := by
  ext t
  have h := edge_put_pow b 1 (t-m)
  simpa only [Nat.cast_one,one_mul,sub_self,exp_zero,pow_one,add_sub_cancel] using h

theorem edge_difference (bμ : Bottom μ m) (bν : Bottom ν m) (eq : μ.coeff m = ν.coeff m)
    (n : ℕ) (z : ℝ) :
    put (μ^n) (n*m+z) - put (ν^n) (n*m+z) =
      exp (n*m-m) * edgeSum (off μ m) (off ν m) (μ.coeff m) n
        (put μ - put ν) (m+z) := by
  have e : (edgeStep μ m)^n - (edgeStep ν m)^n =
      edgeSum (off μ m) (off ν m) (μ.coeff m) n * (off μ m - off ν m) := by
    rw [edgeStep,edgeStep,← eq,edge_expansion (off_commute _ _ _)]
  have f : (off μ m - off ν m) (edgeSeed m) = put μ - put ν := by
    rw [← edge_put bμ,← edge_put bν,← LinearMap.sub_apply,
      edgeStep,edgeStep,← eq,add_sub_add_right_eq_sub]
  rw [← edge_put_pow bμ,← edge_put_pow bν,← mul_sub,← Pi.sub_apply,← LinearMap.sub_apply,
    e,mul_apply_eq_comp,f]

theorem put_under (b : Bottom μ m) {t : ℝ} (ht : t ≤ m) : put μ t = 0 := by
  refine Finset.sum_eq_zero fun i hi => ?_
  change μ.coeff i * max (exp t - exp i) 0 = 0
  rw [max_eq_right (sub_nonpos.mpr (exp_le_exp.mpr (ht.trans (b.2 i hi)))),mul_zero]

end PowerMajorization
