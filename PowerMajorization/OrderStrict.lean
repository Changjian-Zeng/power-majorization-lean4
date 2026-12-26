import PowerMajorization.OrderDifference
import PowerMajorization.OrderBlackwell
import PowerMajorization.Distribution

noncomputable section
namespace PowerMajorization
open Real
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {μ ν δ : Atoms}

theorem middle_tangents {s : ℝ} (hs : 0 < s) (ht : s < 1) :
    Tangents (fun x => exp (s*x)) (fun x => s * exp (s*x) / exp x) := by
  intro x y ne
  have h := strictConvexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (y-x))
    (sub_ne_zero.mpr ne.symm).symm (sub_pos.mpr ht) hs (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,exp_zero,mul_one] at h
  have eq : exp (s*y) = exp (s*x) * exp (s*(y-x)) := by
    rw [← exp_add]
    congr 1
    ring
  have e : exp y - exp x = exp x * (exp (y-x) - 1) := by
    rw [mul_sub,← exp_add,add_sub_cancel,mul_one]
  dsimp only
  rw [eq,e,← mul_assoc,div_mul_cancel₀ _ (exp_pos x).ne']
  exact (mul_lt_mul_of_pos_left h (exp_pos _)).trans_eq (by ring)

theorem log_tangents : Tangents (fun x => x) (fun x => 1 / exp x) := by
  intro x y ne
  have h := add_one_lt_exp (sub_ne_zero.mpr ne.symm)
  have e : exp y - exp x = exp x * (exp (y-x) - 1) := by
    rw [mul_sub,← exp_add,add_sub_cancel,mul_one]
  rw [e,← mul_assoc,div_mul_cancel₀ _ (exp_pos x).ne',one_mul]
  linarith

theorem negative_tangents {s : ℝ} (hs : s < 0) :
    Tangents (fun x => -exp (s*x)) (fun x => -s * exp (s*x) / exp x) := by
  intro x y ne
  have h := add_one_lt_exp (mul_ne_zero hs.ne (sub_ne_zero.mpr ne.symm))
  have h' := mul_le_mul_of_nonpos_left (add_one_le_exp (y-x)) hs.le
  have le : -exp (s*(y-x)) < -1 + -s * (exp (y-x) - 1) := by linarith
  have eq : exp (s*y) = exp (s*x) * exp (s*(y-x)) := by
    rw [← exp_add]
    congr 1
    ring
  have e : exp y - exp x = exp x * (exp (y-x) - 1) := by
    rw [mul_sub,← exp_add,add_sub_cancel,mul_one]
  dsimp only
  rw [eq,e,← mul_assoc,div_mul_cancel₀ _ (exp_pos x).ne',← mul_neg]
  exact (mul_lt_mul_of_pos_left le (exp_pos _)).trans_eq (by ring)

theorem ordered_lower (h : ∀ t : ℝ, overlap μ t ≤ overlap ν t) (hne : μ ≠ ν) :
    LowerTable μ ν ∧ (∀ s : ℝ, 0 < s → s < 1 → moment μ s < moment ν s) := by
  have ne := sub_ne_zero.mpr hne.symm
  have nn (x : ℝ) : 0 ≤ overlap (ν-μ) x := by
    rw [overlap,avg_sub]
    exact sub_nonneg.mpr (h x)
  have mass := ordered_mass ne nn
  have eq : sample (ν-μ) 1 = moment ν 0 - moment μ 0 := by
    rw [sample_zero,moment,avg_sub]
    rfl
  refine ⟨⟨sub_nonneg.mp (mass.trans_eq eq),?_⟩,?_⟩
  · intro he
    have zero : sample (ν-μ) 1 = 0 := by rw [eq,he,sub_self]
    constructor
    · have p := strict_sample ne nn log_tangents (fun _ => by rw [zero,mul_zero])
        (fun _ => Or.inl (by positivity))
      rw [avg_sub] at p
      simpa only [slope,zero_mul,exp_zero,mul_one] using sub_pos.mp p
    · intro s hs
      have p := strict_sample ne nn (negative_tangents hs) (fun _ => by rw [zero,mul_zero])
        (fun x => Or.inl (div_pos (mul_pos (neg_pos.mpr hs) (exp_pos _)) (exp_pos _)))
      have e (ξ : Atoms) : avg ξ (fun x => -exp (s*x)) = -moment ξ s := by
        simp [moment,avg,Finset.sum_neg_distrib]
      rw [avg_sub,e,e] at p
      exact neg_lt_neg_iff.mp (sub_pos.mp p)
  · intro s hs ht
    have p := strict_sample ne nn (middle_tangents hs ht) (fun x => by
      rw [div_mul_cancel₀ _ (exp_pos _).ne']
      exact mul_nonneg (sub_nonneg.mpr (mul_le_of_le_one_left (exp_pos _).le ht.le)) mass)
      (fun _ => Or.inl (by positivity))
    rw [avg_sub] at p
    exact sub_pos.mp p

theorem strict_of_comparison {Y : BinaryClassicalExp ι} {X : BinaryClassicalExp κ}
    (h : Converts Y X) (hne : law Y ≠ law X) : StrictTable (law Y) (law X) := by
  obtain ⟨lo,mid⟩ := ordered_lower (overlap_mono h) hne
  have hf : Converts (flip Y) (flip X) := by
    obtain ⟨K,hp,hq⟩ := h
    exact ⟨K,hq,hp⟩
  have ne : law (flip Y) ≠ law (flip X) := by
    intro e
    apply hne
    apply moment_injective
    intro s
    have eq := congrArg (fun μ => moment μ (1-s)) e
    simpa only [moment_flip,sub_sub_cancel] using eq
  have hi := (ordered_lower (overlap_mono hf) ne).1
  simp only [LowerTable,moment_flip,slope_flip,sub_zero,neg_lt_neg_iff] at hi
  refine ⟨lo,mid,hi.1,fun e => ⟨(hi.2 e).1,?_⟩⟩
  intro s hs
  simpa only [sub_sub_cancel] using (hi.2 e).2 (1-s) (by linarith)

end PowerMajorization
