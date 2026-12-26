import PowerMajorization.Distribution
import PowerMajorization.EdgeMain
noncomputable section
namespace PowerMajorization
open Real Filter Topology AddMonoidAlgebra
variable {μ ν : Atoms} {m l : ℝ}

theorem bottom_mass (hμ : ∀ u ∈ μ.coeff.support, m ≤ u)
    (hν : ∀ u ∈ ν.coeff.support, m ≤ u)
    (h : ∀ᶠ r : ℝ in atTop, moment ν (-r) ≤ moment μ (-r)) :
    ν.coeff m ≤ μ.coeff m := by
  exact le_of_tendsto_of_tendsto (moment_limit hν) (moment_limit hμ)
    (h.mono fun r hr => mul_le_mul_of_nonneg_right hr (exp_pos _).le)

theorem bottom_order (bμ : Bottom μ m) (bν : Bottom ν l)
    (h : ∀ᶠ r : ℝ in atTop, moment ν (-r) ≤ moment μ (-r)) : m ≤ l := by
  by_contra! lt
  have a := bottom_mass (fun i hi => lt.le.trans (bμ.2 i hi)) bν.2 h
  exact lt.not_ge (bμ.2 l (Finsupp.mem_support_iff.mpr (bν.1.trans_le a).ne'))

theorem coeff_product (μ ν : Atoms) (x : ℝ) :
    (μ*ν).coeff x = ∑ i ∈ μ.coeff.support, ∑ j ∈ ν.coeff.support,
      if i+j = x then μ.coeff i * ν.coeff j else 0 := coeff_mul μ ν x

theorem bottom_mul (bμ : Bottom μ m) (bν : Bottom ν l) :
    Bottom (μ*ν) (m+l) ∧ (μ*ν).coeff (m+l) = μ.coeff m * ν.coeff l := by
  have hm := Finsupp.mem_support_iff.mpr bμ.1.ne'
  have hl := Finsupp.mem_support_iff.mpr bν.1.ne'
  have eq : (μ*ν).coeff (m+l) = μ.coeff m * ν.coeff l := by
    rw [coeff_product,Finset.sum_eq_single_of_mem m hm]
    · rw [Finset.sum_eq_single_of_mem l hl]
      · simp
      intro j _ hj
      simp [hj]
    intro i hi ne
    apply Finset.sum_eq_zero
    intro j hj
    exact ite_eq_right (ne_of_gt (add_lt_add_of_lt_of_le (lt_of_le_of_ne (bμ.2 _ hi) (Ne.symm ne))
      (bν.2 _ hj)))
  refine ⟨⟨by rw [eq]; exact mul_pos bμ.1 bν.1,fun u hu => ?_⟩,eq⟩
  by_contra! lt
  refine Finsupp.mem_support_iff.mp hu ?_
  rw [coeff_product]
  exact Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
    ite_eq_right (ne_of_gt (lt.trans_le (add_le_add (bμ.2 _ hi) (bν.2 _ hj))))

theorem bottom_pow (bμ : Bottom μ m) (n : ℕ) :
    Bottom (μ^n) (n*m) ∧ (μ^n).coeff (n*m) = μ.coeff m ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,pow_zero,Nat.cast_zero,zero_mul]
    change Bottom (single 0 1) 0 ∧ (single (0:ℝ) (1:ℝ)).coeff 0 = 1
    simp [Bottom]
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul,one_mul,← ih.2]
    exact bottom_mul ih.1 bμ

theorem put_lb (hμ : Positive μ) (bμ : Bottom μ m) (n : ℕ) (t : ℝ) :
    μ.coeff m ^ n * max (exp t - exp (n*m)) 0 ≤ put (μ^n) t := by
  obtain ⟨hm,eq⟩ := bottom_pow bμ n
  rw [← eq]
  exact Finset.single_le_sum (f := fun u => (μ^n).coeff u * max (exp t-exp u) 0)
    (fun u _ => mul_nonneg (hμ.pow n u) (le_max_right _ _)) (Finsupp.mem_support_iff.mpr hm.1.ne')

theorem put_ub (hμ : Positive μ) (bμ : Bottom μ m) {r : ℝ} (hr : 0 < r)
    (n : ℕ) {t a : ℝ} (ht : t ≤ (n:ℝ)*a) :
    put (μ^n) t ≤ (moment μ (-r)*exp (r*a))^n * max (exp t - exp (n*m)) 0 := by
  rw [mul_pow,← moment_pow,← exp_nat_mul,moment,avg,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro u hu
  dsimp only
  rw [mul_assoc _ _ (exp _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hμ.pow n u)
  by_cases le : u ≤ t
  · have pos : 1 ≤ exp (-r*u)*exp (n*(r*a)) := by
      rw [← exp_add,one_le_exp_iff]
      nlinarith [mul_le_mul_of_nonneg_left (le.trans ht) hr.le]
    exact le_trans (max_le_max (sub_le_sub_left (exp_le_exp.mpr ((bottom_pow bμ n).1.2 _ hu)) _) le_rfl)
      (le_mul_of_one_le_left (le_max_right _ _) pos)
  rw [max_eq_right (sub_nonpos.mpr (exp_le_exp.mpr (lt_of_not_ge le).le))]
  exact mul_nonneg (mul_pos (exp_pos _) (exp_pos _)).le (le_max_right _ _)

theorem strict_edge (hμ : Positive μ) (hν : Positive ν) (bμ : Bottom μ m) (bν : Bottom ν l)
    (le : m ≤ l) (lt : ν.coeff m < μ.coeff m) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, t ≤ (n:ℝ)*(m+η) →
      put (ν^n) t ≤ put (μ^n) t := by
  have lim := moment_limit (μ := ν) (m := m) (fun i hi => le.trans (bν.2 i hi))
  obtain ⟨r,hr,h⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (lim.eventually (gt_mem_nhds lt))).exists
  have c : Continuous (fun x : ℝ => moment ν (-r) * exp (r*(m+x))) := by fun_prop
  have hzero : moment ν (-r)*exp (r*(m+0)) < μ.coeff m := by rwa [add_zero]
  obtain ⟨η,hη,bound⟩ := (eventually_mem_nhdsWithin.and
    ((c.continuousAt (x := 0)).eventually (gt_mem_nhds hzero) |>.filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ))))).exists
  refine ⟨η,hη,Eventually.of_forall fun n t ht => ?_⟩
  apply le_trans (put_ub hν bν hr n ht)
  refine le_trans ?_ (put_lb hμ bμ n t)
  exact mul_le_mul (pow_le_pow_left₀ (mul_nonneg (moment_nonneg hν _) (exp_pos _).le)
    (le_of_lt bound) n) (max_le_max (sub_le_sub_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg n))) _) le_rfl)
    (le_max_right _ _) (pow_nonneg bμ.1.le _)

theorem near_edge (hμ : Positive μ) (hν : Positive ν) (bμ : Bottom μ m) (bν : Bottom ν l)
    (h0 : moment μ 0 = moment ν 0) (h1 : moment μ 1 ≤ moment ν 1)
    (hneg : ∀ s : ℝ, s < 0 → moment ν s < moment μ s) (test : LeftTest μ ν) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, t ≤ (n:ℝ)*(m+η) →
      put (ν^n) t ≤ put (μ^n) t := by
  have lim : ∀ᶠ r : ℝ in atTop, moment ν (-r) ≤ moment μ (-r) :=
    (eventually_gt_atTop 0).mono fun r hr => (hneg _ (neg_lt_zero.mpr hr)).le
  have le := bottom_order bμ bν lim
  rcases (bottom_mass bμ.2 (fun i hi => le.trans (bν.2 i hi)) lim).eq_or_lt with eq|lt
  · have hm : Bottom ν m := ⟨eq.symm ▸ bμ.1,fun i hi => le.trans (bν.2 i hi)⟩
    exact common_edge hμ hν bμ hm eq.symm h0 h1 test
  exact strict_edge hμ hν bμ bν le lt

end PowerMajorization