import PowerMajorization.OrderEncoding
import PowerMajorization.Distribution

noncomputable section
namespace PowerMajorization
open Real
variable {d : ℕ} {a : ℝ}

def countAt (x : ProbVec d) (a : ℝ) := (Finset.univ.filter (fun i => x i = a)).card

theorem countAt_pos (x : ProbVec d) (a : ℝ) : 0 < countAt x a ↔ ∃ i, x i = a := by
  simp [countAt,Finset.card_pos,Finset.Nonempty]

theorem avg_indicator (μ : Atoms) (u : ℝ) :
    avg μ (fun v => if v = u then 1 else 0) = μ.coeff u := by
  by_cases h : u ∈ μ.coeff.support
  · simp [avg,mul_ite,h]
  · simp [avg,mul_ite,h,Finsupp.notMem_support_iff.mp h]

theorem reflected_coeff {ι : Type} [Fintype ι] (X : BinaryClassicalExp ι) (u : ℝ) :
    (law (flip X)).coeff (-u) = exp u * (law X).coeff u := by
  rw [← avg_indicator,avg_flip]
  by_cases h : u ∈ (law X).coeff.support
  · simp [avg,h,mul_comm]
  · simp [avg,mul_ite,h,Finsupp.notMem_support_iff.mp h]

variable [NeZero d]

theorem encode_coeff (x : ProbVec d) (ha : 0 < a) :
    (law (encode x)).coeff (log d + log a) = (d:ℝ)⁻¹ * countAt x a := by
  rw [← avg_indicator,encode_avg,countAt,← Finset.sum_boole]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : 0 < x i
  · have he : log (x i) = log a ↔ x i = a := by
      constructor
      · intro e
        simpa only [exp_log ha,exp_log h] using congrArg exp e
      exact congrArg log
    simp only [h,ite_true,add_right_inj,he]
  · have ne : x i ≠ a := fun e => h (e.symm ▸ ha)
    simp [h,ne]

theorem flip_encode_coeff (x : ProbVec d) (ha : 0 < a) :
    (law (flip (encode x))).coeff (-(log d + log a)) = a * countAt x a := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  rw [reflected_coeff,encode_coeff x ha,exp_add,exp_log hd,exp_log ha]
  field_simp

theorem encode_mass_equal (x y : ProbVec d) (ha : 0 < a) :
    (law (encode x)).coeff (log d + log a) = (law (encode y)).coeff (log d + log a) ↔
      countAt x a = countAt y a := by
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [encode_coeff x ha,encode_coeff y ha,mul_right_inj' (inv_ne_zero hd),Nat.cast_inj]

theorem flip_encode_mass_equal (x y : ProbVec d) (ha : 0 < a) :
    (law (flip (encode x))).coeff (-(log d + log a)) =
      (law (flip (encode y))).coeff (-(log d + log a)) ↔ countAt x a = countAt y a := by
  rw [flip_encode_coeff x ha,flip_encode_coeff y ha,mul_right_inj' ha.ne',Nat.cast_inj]

theorem encode_mem (x : ProbVec d) (ha : 0 < a) :
    log d + log a ∈ (law (encode x)).coeff.support ↔ ∃ i, x i = a := by
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [Finsupp.mem_support_iff,encode_coeff x ha,← countAt_pos]
  simp [hd,Nat.pos_iff_ne_zero]

theorem flip_encode_mem (x : ProbVec d) (ha : 0 < a) :
    -(log d + log a) ∈ (law (flip (encode x))).coeff.support ↔ ∃ i, x i = a := by
  rw [Finsupp.mem_support_iff,flip_encode_coeff x ha,← countAt_pos]
  simp [ha.ne',Nat.pos_iff_ne_zero]

theorem encode_support (x : ProbVec d) (u : ℝ) :
    u ∈ (law (encode x)).coeff.support ↔ ∃ i, 0 < x i ∧ u = log d + log (x i) := by
  constructor
  · intro h
    have e : log d + log (exp (u-log d)) = u := by rw [log_exp,add_sub_cancel]
    obtain ⟨i,hi⟩ := (encode_mem x (exp_pos (u-log d))).mp (e.symm ▸ h)
    exact ⟨i,by rw [hi]; exact exp_pos _,by rw [hi,e]⟩
  · rintro ⟨i,hi,rfl⟩
    exact (encode_mem x hi).mpr ⟨i,rfl⟩

theorem flip_encode_support (x : ProbVec d) (u : ℝ) :
    u ∈ (law (flip (encode x))).coeff.support ↔ ∃ i, 0 < x i ∧ u = -(log d + log (x i)) := by
  have e := reflected_coeff (encode x) (-u)
  rw [neg_neg] at e
  have h : u ∈ (law (flip (encode x))).coeff.support ↔ -u ∈ (law (encode x)).coeff.support := by
    rw [Finsupp.mem_support_iff,e,Finsupp.mem_support_iff]
    simp [(exp_pos _).ne']
  rw [h,encode_support]
  simp only [neg_eq_iff_eq_neg]

def LeastPositive (x : ProbVec d) (a : ℝ) : Prop :=
  0 < a ∧ (∃ i, x i = a) ∧ ∀ i, 0 < x i → a ≤ x i

def GreatestValue (x : ProbVec d) (a : ℝ) : Prop :=
  (∃ i, x i = a) ∧ ∀ i, x i ≤ a

omit [NeZero d] in
theorem GreatestValue.positive {x : ProbVec d} (ha : GreatestValue x a) : 0 < a := by
  by_contra! hn
  have e (i) : x i = 0 := le_antisymm ((ha.2 i).trans hn) (x.nonneg i)
  have eq := x.total
  simp [e] at eq

theorem encode_bottom (x : ProbVec d) (ha : 0 < a) :
    Bottom (law (encode x)) (log d + log a) ↔ LeastPositive x a := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨ha,(encode_mem x ha).mp (Finsupp.mem_support_iff.mpr p.ne'),fun i hi => ?_⟩
    exact (log_le_log_iff ha hi).mp ((add_le_add_iff_left _).mp (h _
      ((encode_mem x hi).mpr ⟨i,rfl⟩)))
  · rintro ⟨_,eq,h⟩
    refine ⟨(law_pos _).pos ((encode_mem x ha).mpr eq),?_⟩
    intro u hu
    obtain ⟨i,hi,rfl⟩ := (encode_support x u).mp hu
    exact add_le_add le_rfl ((log_le_log_iff ha hi).mpr (h i hi))

theorem flip_encode_bottom (x : ProbVec d) (ha : 0 < a) :
    Bottom (law (flip (encode x))) (-(log d + log a)) ↔ GreatestValue x a := by
  constructor
  · rintro ⟨p,h⟩
    refine ⟨(flip_encode_mem x ha).mp (Finsupp.mem_support_iff.mpr p.ne'),fun i => ?_⟩
    rcases (x.nonneg i).eq_or_lt with hi|hi
    · exact hi ▸ ha.le
    exact (log_le_log_iff hi ha).mp ((add_le_add_iff_left _).mp (neg_le_neg_iff.mp (h _
      ((flip_encode_mem x hi).mpr ⟨i,rfl⟩))))
  · rintro ⟨eq,h⟩
    refine ⟨(law_pos _).pos ((flip_encode_mem x ha).mpr eq),?_⟩
    intro u hu
    obtain ⟨i,hi,rfl⟩ := (flip_encode_support x u).mp hu
    exact neg_le_neg (add_le_add le_rfl ((log_le_log_iff hi ha).mpr (h i)))

theorem encode_coincident (x y : ProbVec d) :
    (∃ m, Bottom (law (encode x)) m ∧ Bottom (law (encode y)) m ∧
      (law (encode x)).coeff m = (law (encode y)).coeff m) ↔
    ∃ a, LeastPositive x a ∧ LeastPositive y a ∧ countAt x a = countAt y a := by
  constructor
  · rintro ⟨m,hx,hy,eq⟩
    obtain ⟨i,hi,e⟩ := (encode_support x m).mp (Finsupp.mem_support_iff.mpr hx.1.ne')
    rw [e] at hx hy eq
    exact ⟨x i,(encode_bottom x hi).mp hx,(encode_bottom y hi).mp hy,(encode_mass_equal x y hi).mp eq⟩
  · rintro ⟨a,hx,hy,eq⟩
    exact ⟨_,(encode_bottom x hx.1).mpr hx,(encode_bottom y hx.1).mpr hy,
      (encode_mass_equal x y hx.1).mpr eq⟩

theorem flip_encode_coincident (x y : ProbVec d) :
    (∃ m, Bottom (law (flip (encode x))) m ∧ Bottom (law (flip (encode y))) m ∧
      (law (flip (encode x))).coeff m = (law (flip (encode y))).coeff m) ↔
    ∃ a, GreatestValue x a ∧ GreatestValue y a ∧ countAt x a = countAt y a := by
  constructor
  · rintro ⟨m,hx,hy,eq⟩
    obtain ⟨i,hi,e⟩ := (flip_encode_support x m).mp (Finsupp.mem_support_iff.mpr hx.1.ne')
    rw [e] at hx hy eq
    exact ⟨x i,(flip_encode_bottom x hi).mp hx,(flip_encode_bottom y hi).mp hy,
      (flip_encode_mass_equal x y hi).mp eq⟩
  · rintro ⟨a,hx,hy,eq⟩
    exact ⟨_,(flip_encode_bottom x hx.positive).mpr hx,(flip_encode_bottom y hx.positive).mpr hy,
      (flip_encode_mass_equal x y hx.positive).mpr eq⟩

end PowerMajorization
