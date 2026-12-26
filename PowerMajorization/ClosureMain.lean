import PowerMajorization.Boundary
import PowerMajorization.OrderMembership
import PowerMajorization.ClosureLimit
import PowerMajorization.ClosureStrict

noncomputable section
open Real Set Filter Topology
namespace PowerMajorization

theorem closure_of_membership (main : MembershipStatement) : ClosureStatement := by
  intro d _ x y
  refine ⟨weak_of_closure main,fun h => ?_⟩
  by_cases hy : ∀ i, y i = (d:ℝ)⁻¹
  · exact subset_closure ((main x y).1.mpr (Or.inl ⟨Equiv.refl _,weak_uniform_equal h hy⟩))
  let F (t : ℝ) (i : Fin d) := (1-t)*x i + t*(d:ℝ)⁻¹
  have hf : Tendsto F (𝓝[>] 0) (𝓝 x.val) := by
    have c : Continuous F := by unfold F; fun_prop
    have h0 : F 0 = x.val := by funext i; simp [F]
    rw [← h0]
    exact (c.tendsto _).mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto hf
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with t ht ht'
  let v := uniformMix x (t := t) ht ht'
  have hv (i) : v i = (1-t)*x i + t*(d:ℝ)⁻¹ := rfl
  obtain ⟨hl,hr⟩ := closure_edges h hy ht ht' v hv
  exact (main v y).1.mpr (strict_mix_test h hy ht ht' hv hl hr)

theorem power_closure : ClosureStatement := closure_of_membership power_membership

theorem closure_vectors {d : ℕ} [NeZero d] (y : ProbVec d)
    (v : Fin d → ℝ) :
    v ∈ closure (PowerMajorizationSet d y) ↔
      ∃ x : ProbVec d, x.val = v ∧ WeakTest x y := by
  constructor
  · intro hv
    obtain ⟨w,hw,lim⟩ := mem_closure_iff_seq_limit.mp hv
    have hprob (n : ℕ) : (∀ i, 0 ≤ w n i) ∧ ∑ i, w n i = 1 := by
      obtain ⟨x,hx,_⟩ := hw n
      rw [← hx]
      exact ⟨x.nonneg,x.total⟩
    have hp (i : Fin d) : 0 ≤ v i :=
      ge_of_tendsto (tendsto_pi_nhds.mp lim i) (Eventually.of_forall fun n => (hprob n).1 i)
    have ht : ∑ i, v i = 1 :=
      tendsto_nhds_unique_of_eventuallyEq
        (tendsto_finsetSum Finset.univ (fun i _ => tendsto_pi_nhds.mp lim i))
        tendsto_const_nhds (Eventually.of_forall fun n => (hprob n).2)
    let x : ProbVec d := ⟨v,hp,ht⟩
    exact ⟨x,rfl,(power_closure x y).mp hv⟩
  rintro ⟨x,rfl,hx⟩
  exact (power_closure x y).mpr hx

theorem closure_positive {d : ℕ} [NeZero d] (x y : ProbVec d)
    (hy : ∀ i, 0 < y i) :
    x.val ∈ closure (PowerMajorizationSet d y) ↔
      (∀ s : ℝ, 0 < s → s < 1 → powerSum y s ≤ powerSum x s) ∧
      (∀ s : ℝ, 1 < s → powerSum x s ≤ powerSum y s) ∧
      (∀ i, 0 < x i) ∧ ∀ s : ℝ, s < 0 → powerSum x s ≤ powerSum y s := by
  rw [power_closure x y,WeakTest]
  exact and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun k => k hy,fun k _ => k⟩

theorem closure_with_zero {d : ℕ} [NeZero d] (x y : ProbVec d)
    (hy : ∃ i, y i = 0) :
    x.val ∈ closure (PowerMajorizationSet d y) ↔
      (∀ s : ℝ, 0 < s → s < 1 → powerSum y s ≤ powerSum x s) ∧
      ∀ s : ℝ, 1 < s → powerSum x s ≤ powerSum y s := by
  obtain ⟨i,hi⟩ := hy
  have hn : ¬∀ j, 0 < y j := fun hp => (hp i).ne' hi
  rw [power_closure x y,WeakTest]
  simp only [hn,false_implies,and_true]

end PowerMajorization
