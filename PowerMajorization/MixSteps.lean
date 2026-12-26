import PowerMajorization.MixTable
import PowerMajorization.Repair

noncomputable section
namespace PowerMajorization
open Filter Finset Real

variable {α : Type} [Fintype α] {θ : Law α} {μ : Atoms} {ν : α → Atoms} {m : ℝ}

theorem mix_steps (hv : ∀ i, Positive (ν i)) {i : α} (hi : 0 < θ i) :
    Steps μ (ν i) m ≤ Steps μ (mixLaw θ ν) m := by
  apply AddSubmonoid.closure_mono
  rintro x ⟨pos,mem⟩
  refine ⟨pos,?_⟩
  rcases Finset.mem_union.mp mem with h|h
  · exact Finset.mem_union_left _ h
  exact Finset.mem_union_right _ (mix_mem hv hi h)

theorem mix_left (hv : ∀ i, Positive (ν i))
    (h : ∀ i, 0 < θ i → μ = ν i ∨ StrictTable μ (ν i) ∧ LeftTest μ (ν i)) :
    LeftTest μ (mixLaw θ ν) := by
  classical
  intro h0 m bμ bν eq t bad
  have table (i : α) (hi : 0 < θ i) : μ = ν i ∨ StrictTable μ (ν i) :=
    (h i hi).imp_right And.left
  have all := mix_bottom table hv bμ bν eq h0
  have move (z : ℝ) (i : α) (hi : 0 < θ i) (neg : put μ z < put (ν i) z) :
      ∃ s : ℝ, 0 < s ∧ s ∈ Steps μ (mixLaw θ ν) m ∧ put (ν i) (z-s) < put μ (z-s) := by
    rcases h i hi with e|⟨_,test⟩
    · rw [e] at neg
      exact False.elim ((lt_irrefl _) neg)
    obtain ⟨s,pos,hs,lt⟩ := test ((mix_zero table).2 h0 i hi) m bμ
      (all i hi).1 (all i hi).2 z neg
    exact ⟨s,pos,mix_steps hv hi hs,lt⟩
  let T := {s : ℝ | 0 < s ∧ s ∈ Steps μ (mixLaw θ ν) m ∧
    ∃ i, 0 < θ i ∧ put (ν i) (t-s) < put μ (t-s)}
  have fin : T.Finite := by
    apply (steps_finite μ (mixLaw θ ν) m (t-m)).subset
    rintro s ⟨pos,hs,i,hi,lt⟩
    refine ⟨pos,hs,?_⟩
    by_contra! hlt
    have low : t-s ≤ m := by linarith
    rw [put_low (all i hi).1 low,put_low bμ low] at lt
    exact (lt_irrefl _) lt
  have ne : T.Nonempty := by
    obtain ⟨i,hi,neg⟩ : ∃ i, 0 < θ i ∧ put μ t < put (ν i) t := by
      by_contra! no
      rw [mix_put] at bad
      exact bad.not_ge (mix_upper (f := fun i => put (ν i) t) no).1
    obtain ⟨s,pos,hs,lt⟩ := move t i hi neg
    exact ⟨s,pos,hs,i,hi,lt⟩
  obtain ⟨s,hs,top⟩ := fin.toFinset.exists_max_image id (by
    obtain ⟨u,hu⟩ := ne
    exact ⟨u,fin.mem_toFinset.mpr hu⟩)
  obtain ⟨pos,mem,i,hi,lt⟩ := fin.mem_toFinset.mp hs
  refine ⟨s,pos,mem,?_⟩
  rw [mix_put]
  apply mix_lt _ hi lt
  intro j hj
  by_contra! neg
  obtain ⟨r,pr,hr,good⟩ := move _ j hj neg
  rw [sub_sub] at good
  have bigger : s+r ∈ T :=
    ⟨add_pos pos pr,(Steps μ (mixLaw θ ν) m).add_mem mem hr,j,hj,good⟩
  exact (lt_add_of_pos_right s pr).not_ge (top _ (fin.mem_toFinset.mpr bigger))

end PowerMajorization
