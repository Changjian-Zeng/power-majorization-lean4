import PowerMajorization.OrderEncoding

noncomputable section
namespace PowerMajorization
open Real
variable {ι κ : Type} [Fintype ι] [Fintype κ]

variable {d : ℕ} [NeZero d]

theorem topSum_succ {n : ℕ} (x : Fin n → ℝ) (k : Fin n) :
    topSum x (k.val+1) = topSum x k.val + x k := by
  rw [← sub_eq_iff_eq_add',topSum,topSum,← Finset.sum_sub_distrib,Finset.sum_eq_single k]
  · simp
  · intro j _ ne
    have h : j.val ≠ k.val := fun e => ne (Fin.ext e)
    simp only [show j.val < k.val+1 ↔ j.val < k.val by omega,sub_self]
  · simp

theorem equal_excess_permutation (x y : Law ι)
    (h : ∀ r : ℝ, 0 ≤ r → excess x.val r = excess y.val r) :
    ∃ σ : Equiv.Perm ι, ∀ i, x i = y (σ i) := by
  obtain ⟨a,ha⟩ := sorted_law x
  obtain ⟨b,hb⟩ := sorted_law y
  have e (k : ℕ) : topSum (x.val ∘ a) k = topSum (y.val ∘ b) k := by
    obtain ⟨r,hr,er⟩ := topSum_support ha (fun i => x.nonneg (a i)) k
    obtain ⟨s,hs,es⟩ := topSum_support hb (fun i => y.nonneg (b i)) k
    have le := topSum_le_excess (x.val ∘ a) k s
    have ge := topSum_le_excess (y.val ∘ b) k r
    rw [excess_reindex,h s hs] at le
    rw [excess_reindex] at es er ge
    rw [h r hr] at er
    exact le_antisymm ((sub_le_sub_iff_right _).mp (le.trans_eq es.symm))
      ((sub_le_sub_iff_right _).mp (ge.trans_eq er.symm))
  refine ⟨a.symm.trans b,fun i => ?_⟩
  have eq := e ((a.symm i).val + 1)
  rw [topSum_succ,topSum_succ,e] at eq
  simpa using add_left_cancel eq

theorem encode_permutation (x y : ProbVec d) :
    law (encode y) = law (encode x) ↔ ∃ σ : Equiv.Perm (Fin d), ∀ i, x i = y (σ i) := by
  constructor
  · intro e
    have hx : Majorizes x y :=
      (majorizes_uniform x y).mpr ((blackwell (encode y) (encode x)).mpr fun _ => le_of_eq (by rw [e]))
    have hy : Majorizes y x :=
      (majorizes_uniform y x).mpr ((blackwell (encode x) (encode y)).mpr fun _ => le_of_eq (by rw [e]))
    exact equal_excess_permutation x y (fun r hr =>
      le_antisymm ((majorizes_excess x y).mp hx r hr) ((majorizes_excess y x).mp hy r hr))
  · rintro ⟨σ,hσ⟩
    symm
    exact Fintype.sum_equiv σ _ _ fun i => by simp [encode,hσ,uniform]

theorem encode_moment_lt (x y : ProbVec d) (s : ℝ) :
    moment (law (encode x)) s < moment (law (encode y)) s ↔ powerSum x s < powerSum y s := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  rw [encode_moment,encode_moment,mul_lt_mul_iff_right₀ (mul_pos (inv_pos.mpr hd) (rpow_pos_of_pos hd _))]

theorem encode_lower (x y : ProbVec d) :
    LowerTable (law (encode y)) (law (encode x)) ↔
      supportCount y ≤ supportCount x ∧
      (supportCount y = supportCount x → logSum y < logSum x ∧
        ∀ s : ℝ, s < 0 → powerSum x s < powerSum y s) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  simp only [LowerTable,encode_zero,encode_slope_zero,encode_moment_lt,
    mul_le_mul_iff_right₀ (inv_pos.mpr hd),mul_lt_mul_iff_right₀ (inv_pos.mpr hd),
    mul_right_inj' (inv_pos.mpr hd).ne',Nat.cast_le,Nat.cast_inj]
  exact and_congr_right fun _ => forall_congr' fun h => by rw [h,add_lt_add_iff_left]

theorem vector_criterion (x y : ProbVec d) :
    VectorTest x y ↔ Criterion (encode y) (encode x) := by
  have e : slope (law (encode x)) 1 < slope (law (encode y)) 1 ↔ entropy y < entropy x := by
    rw [encode_slope_one,encode_slope_one,sub_lt_sub_iff_left]
  simp only [VectorTest,Criterion,encode_ne_zero,false_or,encode_permutation,StrictTable,
    encode_lower,e,encode_one,encode_moment_lt,le_refl,true_implies,true_and]
  tauto

end PowerMajorization
