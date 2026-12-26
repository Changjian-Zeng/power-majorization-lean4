import PowerMajorization.OrderEncoding
import PowerMajorization.Extreme

noncomputable section
namespace PowerMajorization
open Real Filter
variable {d : ℕ} [NeZero d] {x y : ProbVec d}

theorem coeff_eval (μ : Atoms) (m : ℝ) :
    avg μ (fun u => if u = m then 1 else 0) = μ.coeff m := by
  by_cases h : m ∈ μ.coeff.support
  · simp [avg,mul_ite,h]
  simp [avg,mul_ite,h,Finsupp.notMem_support_iff.mp h]

theorem flipped_support (x : ProbVec d) (m : ℝ) :
    m ∈ (law (flip (encode x))).coeff.support ↔ -m ∈ (law (encode x)).coeff.support := by
  have eq : (law (flip (encode x))).coeff m = exp (-m) * (law (encode x)).coeff (-m) := by
    rw [← coeff_eval,avg_flip,← coeff_eval (law (encode x)),avg,avg,Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : u = -m
    · simp [hu,mul_comm]
    have ne : -u ≠ m := fun e => hu (by linarith)
    simp [ne,hu]
  simp [Finsupp.mem_support_iff,eq,(exp_pos _).ne']

theorem encoded_support (x : ProbVec d) (m : ℝ) :
    m ∈ (law (encode x)).coeff.support ↔ ∃ i, 0 < x i ∧ log d + log (x i) = m := by
  have pos : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  rw [Finsupp.mem_support_iff,← coeff_eval,encode_avg]
  constructor
  · intro h
    by_contra! e
    apply h
    rw [Finset.sum_eq_zero,mul_zero]
    intro i _
    by_cases hi : 0 < x i
    · simp [hi,e i hi]
    simp [hi]
  rintro ⟨i,hi,e⟩
  apply ne_of_gt
  refine mul_pos (by positivity) (Finset.sum_pos' (fun j _ => ?_) ⟨i,Finset.mem_univ _,?_⟩)
  · split_ifs <;> norm_num
  simp [hi,e]

theorem distinct_uniform (h : ¬∀ i, y i = (d:ℝ)⁻¹) :
    (∃ i, y i < (d:ℝ)⁻¹) ∧ (∃ i, (d:ℝ)⁻¹ < y i) := by
  have e : ∑ _ : Fin d, (d:ℝ)⁻¹ = ∑ i, y i := by
    simpa [uniform] using ((uniform (Fin d)).total.trans y.total.symm)
  push Not at h
  obtain ⟨j,hj⟩ := h
  constructor
  · by_contra! hh
    exact (ne_of_lt (Finset.sum_lt_sum (fun i _ => hh i)
      ⟨j,Finset.mem_univ _,lt_of_le_of_ne (hh j) (Ne.symm hj)⟩)) e
  by_contra! hh
  exact (ne_of_lt (Finset.sum_lt_sum (fun i _ => hh i)
    ⟨j,Finset.mem_univ _,lt_of_le_of_ne (hh j) hj⟩)) e.symm

theorem low_coordinate {m : ℝ} (hm : Bottom (law (encode y)) m)
    (hx : ∀ i, 0 < x i) (h : ∀ s : ℝ, s < 0 → powerSum x s ≤ powerSum y s)
    {j : Fin d} (hj : 0 < y j) (e : log d + log (y j) = m) (i : Fin d) :
    y j ≤ x i := by
  obtain ⟨l,hl⟩ := bottom_exists (law_pos (encode x)) (encode_ne_zero _)
  have le : m ≤ l := by
    refine bottom_order hm hl ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [encode_moment,encode_moment]
    exact mul_le_mul_of_nonneg_left (h _ (neg_lt_zero.mpr hr)) (by positivity)
  have b := le.trans (hl.2 _ ((encoded_support x _).mpr ⟨i,hx i,rfl⟩))
  exact (log_le_log_iff hj (hx i)).mp (by linarith)

theorem high_coordinate {m : ℝ} (hm : Bottom (law (flip (encode y))) m)
    (h : ∀ s : ℝ, 1 < s → powerSum x s ≤ powerSum y s)
    {j : Fin d} (hj : 0 < y j) (e : log d + log (y j) = -m) (i : Fin d) :
    x i ≤ y j := by
  rcases (x.nonneg i).eq_or_lt with hi|hi
  · exact hi.symm.trans_le hj.le
  obtain ⟨l,hl⟩ := bottom_exists (law_pos (flip (encode x))) (flipped_ne_zero_aux x)
  have le : m ≤ l := by
    refine bottom_order hm hl ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    rw [moment_flip,moment_flip,encode_moment,encode_moment]
    exact mul_le_mul_of_nonneg_left (h _ (by linarith)) (by positivity)
  have b := le.trans (hl.2 (-(log d + log (x i))) ((flipped_support x _).mpr
    ((encoded_support x _).mpr ⟨i,hi,by rw [neg_neg]⟩)))
  exact (log_le_log_iff hi hj).mp (by linarith)
  where
    flipped_ne_zero_aux (z : ProbVec d) : law (flip (encode z)) ≠ 0 := by
      intro eq
      have v := moment_flip (encode z) 0
      rw [eq,sub_zero,encode_one,moment,avg_zero] at v
      exact zero_ne_one v

theorem closure_edges (h : WeakTest x y) (hny : ¬∀ i, y i = (d:ℝ)⁻¹)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) (v : ProbVec d)
    (hv : ∀ i, v i = (1-t)*x i + t*(d:ℝ)⁻¹) :
    LeftTest (law (encode y)) (law (encode v)) ∧
    LeftTest (law (flip (encode y))) (law (flip (encode v))) := by
  obtain ⟨⟨l,hl⟩,⟨r,hr⟩⟩ := distinct_uniform hny
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  have vp (i) : 0 < v i := by
    rw [hv]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht'.le) (x.nonneg i)) (by positivity)
  constructor
  · intro eq m hy he
    rw [encode_zero,encode_zero] at eq
    have cnt := Nat.cast_injective (R := ℝ) (mul_left_cancel₀ (by positivity : (d:ℝ)⁻¹ ≠ 0) eq)
    have fy := supportCount_full_iff.mp (cnt.trans (supportCount_full_iff.mpr vp))
    obtain ⟨j,hj,ej⟩ := (encoded_support y m).mp (Finsupp.mem_support_iff.mpr hy.1.ne')
    obtain ⟨i,hi,ei⟩ := (encoded_support v m).mp (Finsupp.mem_support_iff.mpr he.1.ne')
    have je : y j = v i := log_injOn_pos hj hi (by linarith)
    have jm : y j ≤ y l := (log_le_log_iff hj (fy l)).mp (by
      have := hy.2 _ ((encoded_support y _).mpr ⟨l,fy l,rfl⟩)
      linarith)
    have ji := low_coordinate hy (h.2.2 fy).1 (h.2.2 fy).2 hj ej i
    exfalso
    nlinarith [hv i,mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr ji),
      mul_pos ht (sub_pos.mpr (jm.trans_lt hl))]
  intro _ m hy he
  obtain ⟨j,hj,ej⟩ := (encoded_support y _).mp
    ((flipped_support y _).mp (Finsupp.mem_support_iff.mpr hy.1.ne'))
  obtain ⟨i,hi,ei⟩ := (encoded_support v _).mp
    ((flipped_support v _).mp (Finsupp.mem_support_iff.mpr he.1.ne'))
  have je : y j = v i := log_injOn_pos hj hi (by linarith)
  have ji := high_coordinate hy h.2.1 hj ej i
  have jm := high_coordinate (x := y) hy (fun _ _ => le_rfl) hj ej r
  exfalso
  nlinarith [hv i,mul_nonneg (sub_nonneg.mpr ht'.le) (sub_nonneg.mpr ji),
    mul_pos ht (sub_pos.mpr (hr.trans_le jm))]

end PowerMajorization