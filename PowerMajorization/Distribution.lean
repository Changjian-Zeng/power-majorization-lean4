import PowerMajorization.AtomLaws
import PowerMajorization.TiltRate

noncomputable section
namespace PowerMajorization
open Real AddMonoidAlgebra Filter Topology
variable {ι κ : Type} [Fintype ι] [Fintype κ] {μ ν : Atoms}

theorem atom_mul {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    atom (a*c) (b*d) = atom a b * atom c d := by
  rcases ha.eq_or_lt with rfl|ha
  · simp [atom]
  rcases hb.eq_or_lt with rfl|hb
  · simp [atom]
  rcases hc.eq_or_lt with rfl|hc
  · simp [atom]
  rcases hd.eq_or_lt with rfl|hd
  · simp [atom]
  simp only [atom,ha,hb,hc,hd,mul_pos ha hc,mul_pos hb hd,and_self,ite_true,single_mul_single]
  rw [← log_mul (div_pos hb ha).ne' (div_pos hd hc).ne',div_mul_div_comm]

theorem atom_prod {α : Type} (p q : α → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (S : Finset α) : atom (∏ i ∈ S, p i) (∏ i ∈ S, q i) = ∏ i ∈ S, atom (p i) (q i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [atom]; rfl
  | @insert i S hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.prod_insert hi,
      atom_mul (hp i) (hq i) (Finset.prod_nonneg fun j _ => hp j)
        (Finset.prod_nonneg fun j _ => hq j),ih]

theorem law_copies (Y : BinaryClassicalExp ι) (n : ℕ) : law (copies Y n) = law Y ^ n := by
  unfold law
  calc
    _ = ∑ w : Fin n → ι, ∏ j, atom (Y.p (w j)) (Y.q (w j)) :=
      Finset.sum_congr rfl fun w _ => atom_prod _ _ (fun j => Y.p.nonneg (w j))
        (fun j => Y.q.nonneg (w j)) _
    _ = _ := by
      rw [← Fintype.prod_sum (κ := fun _ : Fin n => ι) (fun _ i => atom (Y.p i) (Y.q i))]
      simp

theorem flip_flip (Y : BinaryClassicalExp ι) : flip (flip Y) = Y := rfl

theorem avg_flip (Y : BinaryClassicalExp ι) (f : ℝ → ℝ) :
    avg (law (flip Y)) f = avg (law Y) (fun u => exp u * f (-u)) := by
  rw [avg_law,avg_law]
  apply Finset.sum_congr rfl
  intro i _
  simp only [flip,and_comm (a := 0 < Y.q i)]
  split
  · next h =>
      rw [exp_log (div_pos h.2 h.1),← mul_assoc,mul_div_cancel₀ _ h.1.ne',
        ← log_inv,inv_div]
  rfl

theorem moment_flip (Y : BinaryClassicalExp ι) (s : ℝ) :
    moment (law (flip Y)) s = moment (law Y) (1-s) := by
  rw [moment,avg_flip]
  unfold moment
  congr 1
  funext u
  rw [← exp_add]
  congr 1
  ring

theorem slope_flip (Y : BinaryClassicalExp ι) (s : ℝ) :
    slope (law (flip Y)) s = -slope (law Y) (1-s) := by
  rw [slope,avg_flip,slope,avg,avg,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_left_comm (exp u),← exp_add,show u+s*(-u) = (1-s)*u by ring]
  ring

theorem overlap_flip (Y : BinaryClassicalExp ι) (t : ℝ) :
    overlap (law (flip Y)) (-t) = exp (-t) * overlap (law Y) t := by
  rw [overlap_law,overlap_law,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [flip]
  rw [mul_min_of_nonneg _ _ (exp_pos _).le,← mul_assoc,← exp_add,neg_add_cancel,
    exp_zero,one_mul,min_comm]

theorem overlap_flip_pow (Y : BinaryClassicalExp ι) (n : ℕ) (t : ℝ) :
    overlap (law (flip Y)^n) (-t) = exp (-t) * overlap (law Y ^ n) t := by
  rw [← law_copies,← law_copies]
  exact overlap_flip (copies Y n) t

theorem flip_table {Y : BinaryClassicalExp ι} {X : BinaryClassicalExp κ}
    (h : StrictTable (law Y) (law X)) : StrictTable (law (flip Y)) (law (flip X)) := by
  simp only [StrictTable,LowerTable,moment_flip,slope_flip,sub_zero,sub_self,neg_lt_neg_iff]
  exact ⟨⟨h.2.2.1,fun eq => ⟨(h.2.2.2 eq).1,fun s hs => (h.2.2.2 eq).2 _ (by linarith)⟩⟩,
    fun s hs ht => h.2.1 _ (by linarith) (by linarith),h.1.1,
    fun eq => ⟨(h.1.2 eq).1,fun s hs => (h.1.2 eq).2 _ (by linarith)⟩⟩

theorem moment_nonneg (hp : Positive μ) (s : ℝ) : 0 ≤ moment μ s :=
  Finset.sum_nonneg fun u _ => mul_nonneg (hp u) (exp_pos _).le

theorem slope_pow (μ : Atoms) (n : ℕ) (s : ℝ) :
    slope (μ^n) s = (n:ℝ) * moment μ s ^ (n-1) * slope μ s := by
  have h : moment (μ^n) = fun t => moment μ t ^ n := funext (moment_pow μ n)
  have d := tilt_moment_deriv (μ^n) s
  rw [h] at d
  exact d.unique ((tilt_moment_deriv μ s).pow n)

theorem bottom_exists (hp : Positive μ) (hn : μ ≠ 0) : ∃ m : ℝ, Bottom μ m := by
  have hs : μ.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun h => hn (by ext i; simp [h]))
  exact ⟨_,hp.pos (Finset.min'_mem _ hs),fun u h => Finset.min'_le _ u h⟩

theorem moment_limit {m : ℝ} (h : ∀ u ∈ μ.coeff.support, m ≤ u) :
    Tendsto (fun r : ℝ => moment μ (-r) * exp (r*m)) atTop (𝓝 (μ.coeff m)) := by
  have eq : ∑ u ∈ μ.coeff.support, (if u = m then μ.coeff u else 0) = μ.coeff m := by
    by_cases hm : m ∈ μ.coeff.support
    · simp [hm]
    simp [hm,Finsupp.notMem_support_iff.mp hm]
  rw [← eq]
  simp only [moment,avg,Finset.sum_mul,mul_assoc,← exp_add]
  apply tendsto_finsetSum
  intro x hx
  by_cases hm : x = m
  · subst x
    simp [neg_mul]
  have hx' : m-x < 0 := sub_neg.mpr (lt_of_le_of_ne (h x hx) (Ne.symm hm))
  have he := Real.tendsto_exp_atBot.comp
    (tendsto_id.atTop_mul_const_of_neg hx')
  simpa [Function.comp_def,id,hm,mul_sub,neg_mul,sub_eq_add_neg,add_comm,mul_add] using
    he.const_mul (μ.coeff x)

theorem moment_injective (h : ∀ s : ℝ, moment μ s = moment ν s) : μ = ν := by
  by_contra bad
  let ρ := μ-ν
  have nz : ρ ≠ 0 := sub_ne_zero.mpr bad
  have s : ρ.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr
    (fun e => nz (by ext i; simp [e]))
  let m := ρ.coeff.support.min' s
  have lim := moment_limit (μ := ρ) (m := m) (fun u hu => Finset.min'_le _ u hu)
  have z (r : ℝ) : moment ρ r = 0 := by
    rw [moment,show ρ = μ-ν from rfl,avg_sub,sub_eq_zero]
    exact h r
  simp only [z,zero_mul] at lim
  exact Finsupp.mem_support_iff.mp (Finset.min'_mem _ s)
    (tendsto_nhds_unique lim tendsto_const_nhds)

end PowerMajorization