import PowerMajorization.ClosurePower

noncomputable section
namespace PowerMajorization
open Real Set Filter Topology
variable {d : ℕ} [NeZero d] {x y : ProbVec d}

theorem weak_of_vector (h : VectorTest x y) : WeakTest x y := by
  rcases h with ⟨σ,hσ⟩|⟨hc,hl,hr,_,hn,_⟩
  · have he (s : ℝ) : powerSum x s = powerSum y s := by
      simp only [powerSum,hσ]
      exact Equiv.sum_comp σ (fun i => if 0 < y i then y i ^ s else 0)
    exact ⟨fun s _ _ => (he s).ge,fun s _ => (he s).le,fun hy =>
      ⟨fun i => by rw [hσ]; exact hy _,fun s _ => (he s).le⟩⟩
  · refine ⟨fun s hs ht => (hl s hs ht).le,fun s hs => (hr s hs).le,fun hy => ?_⟩
    have he : supportCount y = supportCount x :=
      le_antisymm hc ((supportCount_bound _).trans_eq (supportCount_full_iff.mpr hy).symm)
    exact ⟨supportCount_full_iff.mp (he.symm.trans (supportCount_full_iff.mpr hy)),
      fun s hs => ((hn he).2 s hs).le⟩

omit [NeZero d] in
private theorem closure_tendsto_power {v : ℕ → ProbVec d}
    (lim : Tendsto (fun n => (v n).val) atTop (𝓝 x.val)) (s : ℝ)
    (hs : 0 < s ∨ ((∀ i, 0 < x i) ∧ ∀ n i, 0 < v n i)) :
    Tendsto (fun n => powerSum (v n) s) atTop (𝓝 (powerSum x s)) := by
  have hw (i : Fin d) : x i ≠ 0 ∨ 0 ≤ s := by
    rcases hs with h|h
    · exact Or.inr h.le
    exact Or.inl (h.1 i).ne'
  have hp : Tendsto (fun n => ∑ i, v n i ^ s) atTop (𝓝 (∑ i, x i ^ s)) := by
    apply tendsto_finsetSum
    intro i _
    exact (Real.continuousAt_rpow_const _ _ (hw i)).tendsto.comp (tendsto_pi_nhds.mp lim i)
  rcases hs with h|h
  · simp_rw [powerSum_eq_sum_of_pos _ h]
    exact hp
  simp_rw [powerSum_eq_sum_of_full h.1,powerSum_eq_sum_of_full (h.2 _)]
  exact hp

omit [NeZero d] in
private theorem closure_full {v : ℕ → ProbVec d}
    (lim : Tendsto (fun n => (v n).val) atTop (𝓝 x.val))
    (hw : ∀ n, WeakTest (v n) y) (hy : ∀ i, 0 < y i) : ∀ i, 0 < x i := by
  intro i
  have hbound (n : ℕ) : 1 ≤ v n i * powerSum y (-1) := by
    have hpos := ((hw n).2.2 hy).1
    have he : (v n i)⁻¹ ≤ powerSum (v n) (-1) := by
      rw [powerSum_eq_sum_of_full hpos,← Real.rpow_neg_one]
      exact Finset.single_le_sum (f := fun j => v n j ^ (-1:ℝ))
        (fun j _ => Real.rpow_nonneg ((v n).nonneg j) _) (Finset.mem_univ i)
    have hu := he.trans (((hw n).2.2 hy).2 _ (by norm_num))
    simpa only [mul_inv_cancel₀ (hpos i).ne'] using
      mul_le_mul_of_nonneg_left hu (hpos i).le
  have he : 1 ≤ x i * powerSum y (-1) :=
    ge_of_tendsto ((tendsto_pi_nhds.mp lim i).mul_const _) (Eventually.of_forall hbound)
  exact lt_of_le_of_ne (x.nonneg i) (fun h => by rw [← h,zero_mul] at he; norm_num at he)

theorem weak_of_closure (main : MembershipStatement)
    (h : x.val ∈ closure (PowerMajorizationSet d y)) : WeakTest x y := by
  obtain ⟨w,hw,hlim⟩ := mem_closure_iff_seq_limit.mp h
  have hs (n : ℕ) : ∃ z : ProbVec d, z.val = w n ∧ WeakTest z y := by
    obtain ⟨z,hz,hz'⟩ := hw n
    exact ⟨z,hz,weak_of_vector ((main z y).1.mp ⟨z,rfl,hz'⟩)⟩
  choose v hv hW using hs
  have hl : Tendsto (fun n => (v n).val) atTop (𝓝 x.val) := by
    simp_rw [hv]
    exact hlim
  refine ⟨fun s hs ht => ?_,fun s hs => ?_,fun hy => ?_⟩
  · exact ge_of_tendsto (closure_tendsto_power hl s (Or.inl hs))
      (Eventually.of_forall fun n => (hW n).1 s hs ht)
  · exact le_of_tendsto (closure_tendsto_power hl s (Or.inl (zero_lt_one.trans hs)))
      (Eventually.of_forall fun n => (hW n).2.1 s hs)
  · have hx := closure_full hl hW hy
    exact ⟨hx,fun s hs => le_of_tendsto
      (closure_tendsto_power hl s (Or.inr ⟨hx,fun n => ((hW n).2.2 hy).1⟩))
      (Eventually.of_forall fun n => ((hW n).2.2 hy).2 s hs)⟩

end PowerMajorization
