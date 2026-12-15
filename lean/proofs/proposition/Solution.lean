import Target

open Polynomial

-- The strip and fixed lemmas are adapted from my proof for L4H topic 982E.

noncomputable def GR.y : (ZMod 2)[X] := X * (X - C 1)
noncomputable def GR.M : (ZMod 2)[X] := X ^ 2 + X + 1
noncomputable def GR.odd (p : (ZMod 2)[X]) :=
  p /ₘ (X ^ p.rootMultiplicity 0 * (X - C 1) ^ p.rootMultiplicity 1)
noncomputable def GR.step (p : (ZMod 2)[X]) := GR.odd (1 + GR.M * p)

open GR

theorem GR.my : M = y + 1 := by
  unfold M y
  rw [CharTwo.sub_eq_add, map_one]
  ring

theorem GR.yn : y ≠ 0 :=
  mul_ne_zero X_ne_zero (monic_X_sub_C _).ne_zero

theorem GR.mn : M ≠ 0 := by
  intro h
  have e := congrArg (eval 0) h
  simp [M] at e

theorem GR.strip (p : (ZMod 2)[X]) : GR.odd (y * p) = GR.odd p := by
  by_cases hp : p = 0
  · simp [hp]
  have h0 : y.rootMultiplicity 0 = 1 := by
    rw [show y = (X - C 0) * (X - C 1) by simp [y],
      rootMultiplicity_mul (mul_ne_zero (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero)]
    rw [rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]
    simp
  have h1 : y.rootMultiplicity 1 = 1 := by
    rw [show y = (X - C 0) * (X - C 1) by simp [y],
      rootMultiplicity_mul (mul_ne_zero (monic_X_sub_C _).ne_zero (monic_X_sub_C _).ne_zero)]
    rw [rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]
    simp
  unfold GR.odd
  rw [rootMultiplicity_mul (mul_ne_zero yn hp), rootMultiplicity_mul (mul_ne_zero yn hp),
    h0, h1, pow_add, pow_add, pow_one, pow_one, mul_mul_mul_comm]
  change y * p /ₘ (y * _) = _
  have hym : y.Monic := monic_X.mul (monic_X_sub_C _)
  have hm := (monic_X (R := ZMod 2)).pow (p.rootMultiplicity 0)
  have hd := hm.mul ((monic_X_sub_C 1).pow (p.rootMultiplicity 1))
  have hc : IsCoprime (X : (ZMod 2)[X]) (X - C 1) := by
    simpa only [map_zero, sub_zero] using
      (isCoprime_X_sub_C_of_isUnit_sub (show IsUnit ((0 : ZMod 2) - 1) by simp))
  have ha : X ^ p.rootMultiplicity 0 ∣ p := by
    simpa only [map_zero, sub_zero] using pow_rootMultiplicity_dvd p 0
  obtain ⟨q,hq⟩ := (hc.pow_left.pow_right).mul_dvd ha (pow_rootMultiplicity_dvd p 1)
  conv_lhs => arg 1; rw [hq, ← mul_assoc]
  conv_rhs => arg 1; rw [hq]
  rw [mul_divByMonic_cancel_left _ (hym.mul hd), mul_divByMonic_cancel_left _ hd]

theorem GR.fixed (p : (ZMod 2)[X]) (h : ∀ x : ZMod 2, p.eval x = 1) :
    GR.odd p = p := by
  have e (x : ZMod 2) : p.rootMultiplicity x = 0 :=
    rootMultiplicity_eq_zero (by simp [IsRoot, h])
  simp [GR.odd, e]

abbrev BP := (ZMod 2)[X]
noncomputable def GR.Y : BP := X - C 1

theorem GR.yp : Y = X + 1 := by rw [Y, CharTwo.sub_eq_add, map_one]

theorem GR.two : (2 : BP) = 0 := by
  rw [one_add_one_eq_two.symm, CharTwo.add_self_eq_zero]

theorem GR.three : (3 : BP) = 1 := by
  calc
    (3 : BP) = 2 + 1 := by ring
    _ = 1 := by rw [two, zero_add]

theorem GR.four : (4 : BP) = 0 := by
  calc
    (4 : BP) = 2 + 2 := by ring
    _ = 0 := CharTwo.add_self_eq_zero _

theorem GR.rm (p : BP) (hp : p ≠ 0) (x : ZMod 2) (k : ℕ) :
    (p^k).rootMultiplicity x = k * p.rootMultiplicity x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero k hp) hp), ih, Nat.succ_mul]

theorem GR.out (a b : ℕ) (p : BP) (h : ∀ x, p.eval x = 1) :
    GR.odd (X^a * Y^b * p) = p := by
  have hp : p ≠ 0 := by intro e; simpa [e] using h 0
  have hx : (X : BP) ≠ 0 := X_ne_zero
  have hy : Y ≠ 0 := (monic_X_sub_C _).ne_zero
  have hn := mul_ne_zero (pow_ne_zero a hx) (pow_ne_zero b hy)
  have e (x : ZMod 2) : p.rootMultiplicity x = 0 :=
    rootMultiplicity_eq_zero (by simp [IsRoot, h])
  have ea (x : ZMod 2) : (X^a * Y^b * p).rootMultiplicity x =
      a * (X - C 0 : BP).rootMultiplicity x + b * Y.rootMultiplicity x := by
    rw [rootMultiplicity_mul (mul_ne_zero hn hp), e, add_zero, rootMultiplicity_mul hn,
      rm _ hx, rm _ hy, map_zero, sub_zero]
  have u : (X^a * Y^b * p).rootMultiplicity 0 = a := by
    rw [ea, Y, rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]
    simp
  have v : (X^a * Y^b * p).rootMultiplicity 1 = b := by
    rw [ea, Y, rootMultiplicity_X_sub_C, rootMultiplicity_X_sub_C]
    simp
  unfold GR.odd
  rw [u, v]
  exact mul_divByMonic_cancel_left _ ((monic_X.pow a).mul ((monic_X_sub_C 1).pow b))

-- Factoring at one is determined by the low two bits of the exponent.
theorem GR.small (i : ℕ) (hi : i < 4) :
    ∃ a r : ℕ, 1 ≤ a ∧ a ≤ 3 ∧ 1 ≤ r ∧ r ≤ 3 ∧ i % 2 = r % 2 ∧
      (a = 3 → i = 1 ∧ r = 3) ∧ Y^a + M = X^r ∧
      ∃ S : BP, S.eval 1 = 1 ∧ 1 + M * X^i = Y^a * S := by
  interval_cases i
  · refine ⟨1, 2, by decide, by decide, by decide, by decide, by decide,
      by decide, ?_, X, by simp, ?_⟩ <;> rw [yp, M] <;> ring_nf <;> simp [two]
  · refine ⟨3, 3, by decide, by decide, by decide, by decide, by decide,
      by decide, ?_, 1, by simp, ?_⟩ <;> rw [yp, M] <;> ring_nf <;> simp [two, three, four]
  · refine ⟨1, 2, by decide, by decide, by decide, by decide, by decide,
      by decide, ?_, X^3 + X + 1, by simp [CharTwo.add_self_eq_zero], ?_⟩ <;>
      rw [yp, M] <;> ring_nf <;> simp [two]
  · refine ⟨2, 1, by decide, by decide, by decide, by decide, by decide,
      by decide, ?_, X^3 + X^2 + 1, by simp [CharTwo.add_self_eq_zero], ?_⟩ <;>
      rw [yp, M] <;> ring_nf <;> simp [two, three]

def GR.Detail (m a r : ℕ) (p : BP) : Prop :=
  1 ≤ a ∧ a ≤ 3 ∧ 1 ≤ r ∧ r ≤ 3 ∧ m % 2 = r % 2 ∧
  (a = 3 → m % 4 = 1 ∧ r = 3) ∧ Y^a + M = X^r ∧
  (∀ x, p.eval x = 1) ∧ 1 + M * X^m = Y^a * p

theorem GR.factor (m : ℕ) (hm : 2 ≤ m) : ∃ a r p, Detail m a r p := by
  obtain ⟨a,r,ha,ha',hr,hr',he,h3,hy,S,hs,hs'⟩ := small (m%4) (by omega)
  have h4 : Y^4 ∣ (X : BP)^(4*(m/4)) + 1 := by
    have u := sub_dvd_pow_sub_pow ((X : BP)^4) 1 (m/4)
    rw [one_pow, ← pow_mul, CharTwo.sub_eq_add, CharTwo.sub_eq_add] at u
    rw [yp, show 4 = 2^(2:ℕ) by decide, add_pow_char_pow, one_pow]
    exact u
  obtain ⟨Q,hQ⟩ := h4
  let P := S + Y^(4-a) * M * X^(m%4) * Q
  have eq : 1 + M * X^m = Y^a * P := by
    have hx : (X : BP)^m = X^(m%4) * (Y^4 * Q + 1) := by
      rw [← hQ, add_assoc, CharTwo.add_self_eq_zero, add_zero, ← pow_add,
        Nat.mod_add_div]
    unfold P
    rw [hx, mul_add (Y^a), ← hs', show Y^a * (Y^(4-a) * M * X^(m%4) * Q) =
      Y^4 * M * X^(m%4) * Q by rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← pow_add,
        Nat.add_sub_of_le (show a ≤ 4 by omega)]]
    ring
  refine ⟨a,r,P,ha,ha',hr,hr',by omega,h3,hy,?_,eq⟩
  intro x
  have hx : x = 0 ∨ x = 1 := by fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases hx with rfl | rfl
  · have e := congrArg (eval (0 : ZMod 2)) eq
    simp [yp, zero_pow (show m ≠ 0 by omega)] at e
    exact e.symm
  · unfold P
    rw [eval_add, eval_mul, eval_mul, eval_mul, eval_pow, Y, eval_sub, eval_X, eval_C,
      sub_self, zero_pow (show 4-a ≠ 0 by omega), zero_mul, zero_mul, zero_mul, add_zero, hs]

theorem GR.dy : y.natDegree = 2 := by
  rw [y, natDegree_mul X_ne_zero (monic_X_sub_C _).ne_zero, natDegree_X, natDegree_X_sub_C]

theorem GR.dm : M.natDegree = 2 := by
  rw [my, natDegree_add_eq_left_of_natDegree_lt (by rw [dy, natDegree_one]; decide), dy]

theorem GR.large {m a r : ℕ} {p : BP} (h : Detail m a r p) (hm : 2 ≤ m) :
    p ≠ 1 := by
  intro he
  obtain ⟨_,ha,_,_,_,_,_,_,eq⟩ := h
  rw [he, mul_one] at eq
  have e := congrArg natDegree eq
  have u : (M * X^m).natDegree = 2 + m := by
    rw [natDegree_mul mn (pow_ne_zero _ X_ne_zero), dm, natDegree_X_pow]
  rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_one, u]; omega), u,
    natDegree_pow, Y, natDegree_X_sub_C] at e
  omega

theorem GR.segment (t : ℕ) (p : BP) (hp : ∀ x, p.eval x = 1) (h : p ≠ 1) :
    let k := 2^t
    step^[k] (p^k) = GR.odd ((1 + M*p)^k) ∧
    ∀ i < k, 0 < (step^[i] (p^k)).natDegree ∧
      (step^[i] (p^k)).natDegree = (p^k).natDegree := by
  intro k
  have hc : IsCoprime (X : BP) (X - C 1) := by
    simpa only [map_zero, sub_zero] using
      (isCoprime_X_sub_C_of_isUnit_sub (show IsUnit ((0 : ZMod 2) - 1) by simp))
  have hd (x : ZMod 2) : X - C x ∣ p + 1 := by
    rw [dvd_iff_isRoot]
    simp [IsRoot, hp, CharTwo.add_self_eq_zero]
  obtain ⟨Q,hQ⟩ := hc.mul_dvd (by simpa using hd 0) (hd 1)
  change p + 1 = y * Q at hQ
  have he : p = 1 + y*Q := by rw [← hQ, add_comm 1, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hn : Q ≠ 0 := by intro e; rw [e, mul_zero, add_zero] at he; exact h he
  let F := fun i : ℕ => 1 + y ^ (k-i) * M ^ i * Q^k
  have hf (i : ℕ) (hi : i < k) : GR.odd (F i) = F i := by
    apply fixed
    intro x
    have hy : y.eval x = 0 := by rw [y, eval_mul, eval_sub, eval_X, eval_C]; fin_cases x <;> decide
    simp [F, hy, zero_pow (show k-i ≠ 0 by omega)]
  have e0 : p^k = F 0 := by
    unfold F k
    rw [he, add_pow_char_pow, one_pow, mul_pow, Nat.sub_zero, pow_zero, mul_one]
  have it (i : ℕ) (hi : i ≤ k) : step^[i] (p^k) = GR.odd (F i) := by
    induction i with
    | zero => rw [Function.iterate_zero_apply, hf 0 (by unfold k; positivity), e0]
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih (by omega), hf i hi]
      have u : 1 + M * F i = y * F (i+1) := by
        unfold F
        rw [show k-i = (k-(i+1))+1 by omega, pow_succ, pow_succ M, mul_add, mul_one,
          ← add_assoc, show 1 + M = y by rw [my, add_comm 1, add_assoc,
            CharTwo.add_self_eq_zero, add_zero]]
        ring
      unfold step
      rw [u, strip]
  have fd (i : ℕ) (hi : i < k) : (F i).natDegree = k*2 + k*Q.natDegree := by
    have hv : (y^(k-i) * M^i * Q^k).natDegree = k*2 + k*Q.natDegree := by
      rw [natDegree_mul (mul_ne_zero (pow_ne_zero _ yn) (pow_ne_zero _ mn)) (pow_ne_zero _ hn),
        natDegree_mul (pow_ne_zero _ yn) (pow_ne_zero _ mn), natDegree_pow,
        natDegree_pow, natDegree_pow, dy, dm]
      omega
    unfold F
    rw [natDegree_add_eq_right_of_natDegree_lt (by rw [natDegree_one, hv]; omega), hv]
  constructor
  · rw [it k le_rfl]
    have hu : 1 + M*p = y * (1 + M*Q) := by
      rw [he, mul_add, mul_one, ← add_assoc,
        show 1 + M = y by rw [my, add_comm 1, add_assoc, CharTwo.add_self_eq_zero, add_zero]]
      ring
    rw [hu, mul_pow]
    have st (j : ℕ) (R : BP) : GR.odd (y^j*R) = GR.odd R := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ', mul_assoc, strip, ih]
    rw [st]
    unfold F k
    rw [Nat.sub_self, pow_zero, one_mul, add_pow_char_pow, one_pow, mul_pow]
  · intro i hi
    rw [it i hi.le, hf i hi, fd i hi, e0, fd 0 (by omega)]
    exact ⟨by omega, rfl⟩

theorem GR.progress {m a r : ℕ} {p : BP} (h : Detail m a r p)
    (hm : 6 ≤ m) (t : ℕ) :
    ∃ z b s q, Detail z b s q ∧ m = 2*z+r ∧
      step^[2^t] (p^(2^t)) = q^(2^(t+1)) := by
  have se := (segment t p h.2.2.2.2.2.2.2.1 (large h (by omega))).1
  obtain ⟨_,ha,_,hr,he,h3,hy,_,eq⟩ := h
  let z := (m-r)/2
  have mz : m = 2*z+r := by unfold z; omega
  obtain ⟨b,s,q,hq⟩ := factor z (by omega)
  refine ⟨z,b,s,q,hq,mz,?_⟩
  obtain ⟨hb,_,_,_,hz,_,hu,hv,hq⟩ := hq
  have hab : a ≤ 2*b := by
    by_cases e : a = 3
    · obtain ⟨h4,h5⟩ := h3 e
      by_contra hh
      have eb : b = 1 := by omega
      rw [eb, pow_one, yp, M] at hu
      have ht : (X + 1 + (X^2 + X + 1) : BP) = X^2 := by ring_nf; simp [two]
      rw [ht] at hu
      have hs := congrArg natDegree hu
      rw [natDegree_X_pow, natDegree_X_pow] at hs
      omega
    · omega
  have hd : 1 + M*p = X^r * Y^(2*b-a) * q^2 := by
    apply mul_left_cancel₀ (pow_ne_zero a (show Y ≠ 0 from (monic_X_sub_C _).ne_zero))
    calc
      Y^a * (1 + M*p) = (Y^a + M) + M^2 * X^m := by
        rw [mul_add, mul_one, mul_left_comm, ← eq]
        ring
      _ = X^r * (1 + M * X^z)^2 := by
        rw [hy, mz, pow_add, pow_mul, show (1 + M * X^z)^2 =
          1 + M^2 * X^(2*z) by
            have u := add_pow_char_pow (1 : BP) (M * X^z) 2 1
            rw [pow_one, one_pow, mul_pow, ← pow_mul, Nat.mul_comm z] at u
            exact u]
        rw [pow_mul]
        ring
      _ = Y^a * (X^r * Y^(2*b-a) * q^2) := by
        rw [hq, mul_pow, ← pow_mul, Nat.mul_comm b,
          show Y^(2*b) = Y^a * Y^(2*b-a) by rw [← pow_add, Nat.add_sub_of_le hab]]
        ring
  rw [se, hd, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
    pow_succ', out _ _ _ (by intro x; simp [hv])]

noncomputable def GR.initial (n : ℕ) : BP := X^n + X + 1

theorem GR.stage (n t : ℕ) (hn : 4*2^t < n) :
    ∃ m a r p, Detail m a r p ∧ n ≤ (m+3)*2^t ∧
      step^[2^t] (GR.odd (initial n)) = p^(2^t) := by
  induction t with
  | zero =>
    rw [pow_zero] at hn ⊢
    let m := n-3
    obtain ⟨a,r,p,h⟩ := factor m (by unfold m; omega)
    refine ⟨m,a,r,p,h,by unfold m; omega,?_⟩
    have h0 : GR.odd (initial n) = initial n := by
      apply fixed
      intro x
      have hx : x = 0 ∨ x = 1 := by fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
      rcases hx with rfl | rfl <;> simp [initial, zero_pow (show n ≠ 0 by omega), CharTwo.add_self_eq_zero]
    have u : 1 + M * initial n = X^3 * Y^a * p := by
      rw [mul_assoc, ← h.2.2.2.2.2.2.2.2, initial, show n=m+3 by unfold m; omega,
        pow_add, M]
      ring_nf
      simp [two]
    rw [Function.iterate_one, h0, step, u, out _ _ _ h.2.2.2.2.2.2.2.1, pow_one]
  | succ t ih =>
    rw [pow_succ] at hn
    obtain ⟨m,a,r,p,h,hm,hs⟩ := ih (by omega)
    have hl : 6 ≤ m := by
      by_contra hh
      have hle := Nat.mul_le_mul_right (2^t) (show m+3 ≤ 8 by omega)
      omega
    obtain ⟨z,b,s,q,hq,he,hstep⟩ := progress h hl t
    refine ⟨z,b,s,q,hq,?_,?_⟩
    · have hr := h.2.2.2.1
      rw [pow_succ, ← mul_assoc, mul_right_comm]
      exact hm.trans (Nat.mul_le_mul_right _ (by omega))
    · rw [show 2^(t+1) = 2^t + 2^t by rw [pow_succ]; omega, Function.iterate_add_apply, hs]
      simpa only [pow_succ, Nat.mul_two] using hstep

theorem wishpool_solution : wishpool_target_prop := by
  intro n _ A deg t _ hn
  have bound : 4*2^t < n := by rw [pow_add] at hn; omega
  obtain ⟨m,a,r,p,h,hm,hs⟩ := stage n t bound
  have hl : 2 ≤ m := by
    by_contra e
    have u := Nat.mul_le_mul_right (2^t) (show m+3 ≤ 4 by omega)
    omega
  have w := (segment t p h.2.2.2.2.2.2.2.1 (large h hl)).2
  have e (k : ℕ) : GallardoRahavandrainyCollatz312.oddSeq A k =
      step^[k] (GR.odd (initial n)) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [GallardoRahavandrainyCollatz312.oddSeq, ih, Function.iterate_succ_apply']
      rfl
  refine ⟨2^t, by rintro rfl; rfl, by rintro rfl; rfl, ?_, ?_⟩
  · unfold deg
    rw [e, hs]
    exact (w 0 (by positivity)).1
  · intro j hj
    unfold deg
    rw [e, e, Nat.add_comm, Function.iterate_add_apply, hs]
    exact (w j hj).2
