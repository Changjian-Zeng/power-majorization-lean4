import PowerMajorization.EdgeGrowth

noncomputable section
namespace PowerMajorization
open Module Filter Finset Real

variable {A B : EdgeOperator} {S : AddSubmonoid ℝ} {δ m p s : ℝ} {μ ν : Atoms}

def EdgeAbsorbs (A B : EdgeOperator) (p m s : ℝ) : Prop :=
  ∀ C : ℝ, 0 ≤ C → ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (f : ℝ → ℝ), (∀ x, 0 ≤ f x) → (∀ x, x ≤ m → f x = 0) →
      ∀ t : ℝ, t ≤ m + n*η →
        C * edgeSum A B p n (fun y => f (y-s)) t ≤ edgeSum A B p n f t

theorem edge_shift_atom (hμ : Positive μ) (hs : 0 < s) (h : m+s ∈ μ.coeff.support) :
    ∃ w : ℝ, 0 < w ∧ ∀ f : ℝ → ℝ, (∀ x, 0 ≤ f x) →
      ∀ t, w * f (t-s) ≤ off μ m f t := by
  have h' : m+s ∈ μ.coeff.support.erase m :=
    Finset.mem_erase.mpr ⟨(lt_add_of_pos_right m hs).ne',h⟩
  refine ⟨μ.coeff (m+s) * exp s,mul_pos (hμ.pos h) (exp_pos _),fun f hf t => ?_⟩
  rw [off_apply]
  have bd := Finset.single_le_sum (f := fun u => μ.coeff u * exp (u-m) * f (t-(u-m)))
    (fun u _ => mul_nonneg (mul_nonneg (hμ u) (exp_pos _).le) (hf _)) h'
  simpa only [add_sub_cancel_left] using bd

theorem edge_slice_add (h : Commute A B) (ha : EdgePath S δ A) (hb : EdgePath S δ B)
    {R : EdgeOperator} (hr : R = A ∨ R = B) (k : ℕ)
    {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (t : ℝ) :
    edgeSlice A B k (R f) t ≤ edgeSlice A B (k+1) f t := by
  have hc : Commute (edgeSlice A B k) R := by
    apply Commute.sum_left
    intro i _
    rcases hr with rfl|rfl
    · exact ((Commute.refl _).pow_left i).mul_left (h.symm.pow_left _)
    exact (h.pow_left i).mul_left ((Commute.refl _).pow_left _)
  rw [← mul_apply_eq_comp,hc.eq]
  rcases hr with rfl|rfl
  · rw [edgeSlice_left,LinearMap.add_apply,Pi.add_apply]
    exact le_add_of_nonneg_right ((hb.pow _).nonneg hf t)
  rw [edgeSlice_right h,LinearMap.add_apply,Pi.add_apply]
  exact le_add_of_nonneg_right ((ha.pow _).nonneg hf t)

theorem edge_absorb_generator (h : Commute A B) (ha : EdgePath S δ A) (hb : EdgePath S δ B)
    (hd : 0 < δ) (hp : 0 < p) (hs : 0 < s)
    {R : EdgeOperator} (hr : R = A ∨ R = B)
    (atom : ∃ w : ℝ, 0 < w ∧ ∀ f : ℝ → ℝ, (∀ x, 0 ≤ f x) →
        ∀ t, w * f (t-s) ≤ R f t) : EdgeAbsorbs A B p m s := by
  obtain ⟨w,hw,one⟩ := atom
  intro C hC
  obtain ⟨η,hη,growth⟩ := edgeWeight_growth hp hd (div_nonneg hC hw.le)
  refine ⟨η,hη,?_⟩
  filter_upwards [growth] with n hn f hf hz t ht
  apply le_trans _ (edgeSum_successor A B p n f t (hf t) hp.le)
  rw [edgeSum_apply,Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  let g := fun y => f (y-s)
  have hsl := ha.slice hb k
  have nonneg := hsl.nonneg (f := g) (fun y => hf _) t
  have nn := (ha.slice hb (k+1)).nonneg hf t
  by_cases active : k*δ < n*η
  · have le : edgeSlice A B k (w • g) t ≤ edgeSlice A B k (R f) t :=
      hsl.mono (fun y => one f hf y) t
    rw [map_smul,Pi.smul_apply,smul_eq_mul] at le
    calc
      _ = (C / w * edgeWeight p n k) * (w * edgeSlice A B k g t) := by
        rw [← mul_assoc (C / w * edgeWeight p n k),mul_right_comm (C/w) _ w,
          div_mul_cancel₀ C hw.ne',mul_assoc]
      _ ≤ _ := mul_le_mul (hn k active) (le.trans (edge_slice_add h ha hb hr k hf t))
        (mul_nonneg hw.le nonneg) (edgeWeight_nonneg hp.le _ _)
  have z : edgeSlice A B k g t = 0 :=
    hsl.vanish (m := m) (fun y hy => hz _ (by linarith)) (by linarith)
  change C * (edgeWeight p n k * edgeSlice A B k g t) ≤ _
  rw [z,mul_zero,mul_zero]
  exact mul_nonneg (edgeWeight_nonneg hp.le n _) nn

theorem EdgeAbsorbs.add {u : ℝ} (hs : EdgeAbsorbs A B p m s)
    (hu : EdgeAbsorbs A B p m u) (hu0 : 0 ≤ u) : EdgeAbsorbs A B p m (s+u) := by
  intro C hC
  obtain ⟨η,hη,h⟩ := hs C hC
  obtain ⟨θ,hθ,g⟩ := hu 1 one_pos.le
  refine ⟨min η θ,lt_min hη hθ,?_⟩
  filter_upwards [h,g] with n hn gn f hf hz t ht
  have le := hn (fun x => f (x-u)) (fun x => hf _) (fun x hx => hz _ (by linarith)) t
    (ht.trans (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)) _))
  have le' := gn f hf hz t
    (ht.trans (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)) _))
  rw [one_mul] at le'
  simpa only [sub_sub] using le.trans le'

theorem edge_absorb_step (hμ : Positive μ) (hν : Positive ν) (bμ : Bottom μ m) (bν : Bottom ν m)
    (hs : 0 < s) (step : s ∈ Steps μ ν m) :
    EdgeAbsorbs (off μ m) (off ν m) (μ.coeff m) m s := by
  obtain ⟨δ,hd,ha,hb⟩ := common_path hμ hν bμ bν
  have claim : s = 0 ∨ (0 < s ∧ EdgeAbsorbs (off μ m) (off ν m) (μ.coeff m) m s) := by
    clear hs
    induction step using AddSubmonoid.closure_induction with
    | zero => exact Or.inl rfl
    | mem x hx =>
      obtain ⟨pos,mem⟩ := hx
      refine Or.inr ⟨pos,?_⟩
      rcases Finset.mem_union.mp mem with h|h
      · exact edge_absorb_generator (off_commute μ ν m) ha hb hd bμ.1 pos
          (Or.inl rfl) (edge_shift_atom hμ pos h)
      exact edge_absorb_generator (off_commute μ ν m) ha hb hd bμ.1 pos
        (Or.inr rfl) (edge_shift_atom hν pos h)
    | add x y _ _ hx hy =>
      rcases hx with rfl|⟨px,ax⟩
      · rwa [zero_add]
      rcases hy with rfl|⟨py,ay⟩
      · rw [add_zero]; exact Or.inr ⟨px,ax⟩
      exact Or.inr ⟨add_pos px py,ax.add ay py.le⟩
  exact (claim.resolve_left hs.ne').2

end PowerMajorization
