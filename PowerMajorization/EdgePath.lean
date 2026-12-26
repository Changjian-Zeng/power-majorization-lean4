import PowerMajorization.EdgeShift

noncomputable section
namespace PowerMajorization
open Module Finset Real

def EdgePath (S : AddSubmonoid ℝ) (δ : ℝ) (A : EdgeOperator) : Prop :=
  ∀ (f : ℝ → ℝ) (t : ℝ), (∀ s ∈ S, δ ≤ s → 0 ≤ f (t-s)) → 0 ≤ A f t

variable {S : AddSubmonoid ℝ} {δ ε : ℝ} {A B : EdgeOperator} {μ ν : Atoms} {m : ℝ}

theorem EdgePath.mul (ha : EdgePath S δ A) (hb : EdgePath S ε B) :
    EdgePath S (δ+ε) (A*B) := by
  intro f t h
  rw [mul_apply_eq_comp]
  refine ha _ _ fun u hu du => hb _ _ fun v hv dv => ?_
  rw [sub_sub]
  exact h _ (S.add_mem hu hv) (add_le_add du dv)

theorem EdgePath.pow (ha : EdgePath S δ A) (k : ℕ) : EdgePath S (k*δ) (A^k) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_mul,pow_zero]
    intro f t h
    simpa only [one_apply_eq_self,sub_zero] using h 0 S.zero_mem le_rfl
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul,pow_succ]
    exact ih.mul ha

theorem EdgePath.slice (ha : EdgePath S δ A) (hb : EdgePath S δ B) (k : ℕ) :
    EdgePath S (k*δ) (edgeSlice A B k) := by
  intro f t h
  rw [edgeSlice,LinearMap.sum_apply,Finset.sum_apply]
  refine Finset.sum_nonneg fun i hi => ?_
  have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have e := (ha.pow i).mul (hb.pow (k-i))
  rw [← add_mul,← Nat.cast_add,Nat.add_sub_of_le hi'] at e
  exact e f t h

theorem EdgePath.mono (ha : EdgePath S δ A) {f g : ℝ → ℝ} (le : ∀ t, f t ≤ g t) (t : ℝ) :
    A f t ≤ A g t := by
  have h := ha (g-f) t (fun _ _ _ => sub_nonneg.mpr (le _))
  rwa [map_sub,Pi.sub_apply,sub_nonneg] at h

theorem EdgePath.nonneg (ha : EdgePath S δ A) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) (t : ℝ) :
    0 ≤ A f t := ha f t (fun _ _ _ => hf _)

theorem EdgePath.vanish (ha : EdgePath S δ A) {f : ℝ → ℝ} (hf : ∀ t, t ≤ m → f t = 0)
    {t : ℝ} (ht : t ≤ m + δ) : A f t = 0 := by
  have h (s : ℝ) (hs : δ ≤ s) : f (t-s) = 0 := hf _ (by linarith)
  have neg := ha (-f) t (fun s _ hs => by rw [Pi.neg_apply,h s hs,neg_zero])
  rw [map_neg,Pi.neg_apply,neg_nonneg] at neg
  exact le_antisymm neg (ha f t (fun s _ hs => (h s hs).ge))

theorem edgeWeight_nonneg {p : ℝ} (hp : 0 ≤ p) (n k : ℕ) :
    0 ≤ edgeWeight p n k := by unfold edgeWeight; positivity

theorem EdgePath.total (ha : EdgePath S δ A) (hb : EdgePath S δ B)
    (hd : 0 ≤ δ) {p : ℝ} (hp : 0 ≤ p) (n : ℕ) : EdgePath S 0 (edgeSum A B p n) := by
  intro f t h
  rw [edgeSum_apply]
  refine Finset.sum_nonneg fun k _ => mul_nonneg (edgeWeight_nonneg hp _ _) ?_
  exact ha.slice hb k f t (fun s hs le => h _ hs ((mul_nonneg (Nat.cast_nonneg _) hd).trans le))

theorem off_path (hμ : Positive μ)
    (hs : ∀ u ∈ μ.coeff.support.erase m, u-m ∈ S ∧ δ ≤ u-m) : EdgePath S δ (off μ m) := by
  intro f t h
  rw [off_apply]
  refine Finset.sum_nonneg fun u hu => mul_nonneg (mul_nonneg (hμ u) (exp_pos _).le) ?_
  exact h _ (hs u hu).1 (hs u hu).2

theorem common_path (hμ : Positive μ) (hν : Positive ν) (bμ : Bottom μ m) (bν : Bottom ν m) :
    ∃ δ : ℝ, 0 < δ ∧ EdgePath (Steps μ ν m) δ (off μ m) ∧ EdgePath (Steps μ ν m) δ (off ν m) := by
  let T := (μ.coeff.support.erase m) ∪ (ν.coeff.support.erase m)
  have hi (u : ℝ) (hu : u ∈ T) : 0 < u - m ∧ m + (u-m) ∈ μ.coeff.support ∪ ν.coeff.support := by
    rw [add_sub_cancel]
    rcases Finset.mem_union.mp hu with h|h
    · obtain ⟨ne,mem⟩ := Finset.mem_erase.mp h
      exact ⟨sub_pos.mpr (lt_of_le_of_ne (bμ.2 u mem) ne.symm),Finset.mem_union_left _ mem⟩
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp h
    exact ⟨sub_pos.mpr (lt_of_le_of_ne (bν.2 u mem) ne.symm),Finset.mem_union_right _ mem⟩
  obtain ⟨δ,pos,low⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ T, δ ≤ u-m := by
    by_cases h : T.Nonempty
    · obtain ⟨x,hx,le⟩ := Finset.exists_min_image T (fun u => u-m) h
      exact ⟨_,(hi x hx).1,le⟩
    exact ⟨1,one_pos,fun x hx => False.elim (h ⟨x,hx⟩)⟩
  have step (u : ℝ) (hu : u ∈ T) : u-m ∈ Steps μ ν m ∧ δ ≤ u-m :=
    ⟨AddSubmonoid.subset_closure (hi u hu),low u hu⟩
  exact ⟨δ,pos,off_path hμ (fun u hu => step u (Finset.mem_union_left _ hu)),
    off_path hν (fun u hu => step u (Finset.mem_union_right _ hu))⟩

theorem left_test_of_power (hμ : Positive μ) (hν : Positive ν) {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ t : ℝ, put (ν^n) t ≤ put (μ^n) t) : LeftTest μ ν := by
  intro _ m bμ bν eq t neg
  by_contra! ht
  obtain ⟨δ,hd,hA,hB⟩ := common_path hμ hν bμ bν
  let f := put ν - put μ
  have hf : 0 < f t := sub_pos.mpr neg
  have good : ∀ s ∈ Steps μ ν m, 0 ≤ s → 0 ≤ f (t-s) := by
    intro s hs h0
    rcases h0.eq_or_lt with h'|h'
    · rw [← h',sub_zero]
      exact hf.le
    exact sub_nonneg.mpr (ht s h' hs)
  have pos : 0 < edgeSum (off μ m) (off ν m) (μ.coeff m) n f t := by
    rw [edgeSum_apply]
    apply Finset.sum_pos'
    · intro k _
      refine mul_nonneg (edgeWeight_nonneg bμ.1.le n k) ?_
      exact hA.slice hB k f t (fun s hs le => good s hs ((mul_nonneg (Nat.cast_nonneg _) hd.le).trans le))
    refine ⟨0,Finset.mem_range.mpr hn,?_⟩
    rw [edgeSlice_zero,one_apply_eq_self]
    apply mul_pos _ hf
    exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hn)) (pow_pos bμ.1 _)
  have bad := (edge_difference bμ bν eq n (t-m)).symm.ge.trans' (sub_nonneg.mpr (h _))
  rw [add_sub_cancel,← neg_sub (put ν),map_neg,Pi.neg_apply,mul_neg,neg_nonneg] at bad
  exact (mul_pos (exp_pos _) pos).not_ge bad

end PowerMajorization
