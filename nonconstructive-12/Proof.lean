import Mathlib

set_option autoImplicit false

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace CryptographyReproduction.PSF

theorem p9e7ad6d2fa_coef_e66ed1c4 : (
  let V : Type := Finset (Fin 12)
  let C : Type := Finset (Fin 4)
  let Y : V := {0, 1, 2, 3}
  let L : Fin 4 → Fin 12 := ![4, 5, 6, 7]
  let R : Fin 4 → Fin 12 := ![8, 9, 10, 11]
  let A : V → C := fun x => Finset.univ.filter (fun i : Fin 4 => L i ∈ x ∧ R i ∈ x)
  let G : C → V → Bool := fun c x => if Y ⊆ x then decide ((c ∩ A x).card % 2 = 1) else false
  ∀ (c : C) (S : V), 6 < S.card → (S.powerset.filter (fun T => G c T = true)).card % 2 = 0
) :=
by
  intro V C Y L R A G c S hS
  let M (i : Fin 4) : Finset (Fin 12) := insert (L i) (insert (R i) Y)
  have mono (M : Finset (Fin 12)) (hlt : M.card < S.card) :
      (∑ T ∈ S.powerset, (if M ⊆ T then 1 else 0 : ZMod 2)) = 0 := by
    rw [Finset.sum_boole]
    by_cases h : M ⊆ S
    · have e : S.powerset.filter (fun T => M ⊆ T) = Finset.Icc M S := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_Icc]
        exact and_comm
      rw [e, Finset.card_Icc_finset h, Nat.cast_pow]
      have hz : (2 : ZMod 2) = 0 := by decide
      have hn : S.card - M.card ≠ 0 := by omega
      simp [hz, hn]
    · have e : S.powerset.filter (fun T => M ⊆ T) = ∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro T hT
        obtain ⟨ht, hm⟩ := Finset.mem_filter.mp hT
        exact h (hm.trans (Finset.mem_powerset.mp ht))
      simp [e]
  have bit (n : ℕ) : (if n % 2 = 1 then 1 else 0 : ZMod 2) = ↑n := by
    rw [← ZMod.natCast_mod n 2]
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h | h <;> simp [h]
  have point (T : V) : (if G c T = true then 1 else 0 : ZMod 2) =
      ∑ i ∈ c, (if M i ⊆ T then 1 else 0 : ZMod 2) := by
    rw [Finset.sum_boole]
    by_cases hy : Y ⊆ T
    · have he : c.filter (fun i => M i ⊆ T) = c ∩ A T := by
        ext i
        rw [Finset.mem_filter, Finset.mem_inter]
        simp [M, A, Finset.insert_subset_iff, hy]
      simp only [G, if_pos hy, decide_eq_true_eq, he]
      exact bit _
    · have he : c.filter (fun i => M i ⊆ T) = ∅ := by
        simp [M, Finset.insert_subset_iff, hy]
      simp [G, hy, he]
  have hY : Y.card = 4 := by decide
  have small (i : Fin 4) : (M i).card < S.card := by
    have h₁ := Finset.card_insert_le (R i) Y
    have h₂ := Finset.card_insert_le (L i) (insert (R i) Y)
    dsimp only [M]
    omega
  have parity : ((S.powerset.filter (fun T => G c T = true)).card : ZMod 2) = 0 := by
    rw [← Finset.sum_boole]
    simp_rw [point]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun i _ => mono (M i) (small i))
  simpa only [ZMod.val_natCast, ZMod.val_zero] using congrArg ZMod.val parity

theorem p9e7ad6d2fa_slice_c31be6eb : (
  let V : Type := Finset (Fin 12)
  let Y : V := {0, 1, 2, 3}
  let F : Finset V := Finset.univ.filter (fun x : V => Y ⊆ x)
  let W : (V → Bool) → V → ℤ := fun f a => Finset.univ.sum (fun x : V => if Bool.xor (f x) (decide ((a ∩ x).card % 2 = 1)) then (-1 : ℤ) else 1)
  ∀ (g f k : V → Bool), (∀ x, x ∉ F → g x = false) → (∀ a, abs (W f a) = (2 : ℤ)^6) → (∀ a, abs (W k a) = (2 : ℤ)^6) → (∀ x, g x = Bool.xor (f x) (k x)) → (16 : ℤ) ∣ F.sum (fun x => if g x then (1 : ℤ) else 0)
) :=
by
  intro V Y F W g f k ho hf hk he
  let D : V := Finset.univ \ Y
  let sgn (b : Bool) : ℤ := if b then -1 else 1
  let bit (i : Fin 12) (x : V) : ℤ := if i ∈ x then -1 else 1
  let χ (a x : V) : ℤ := ∏ i ∈ a, bit i x
  have hχ (a x : V) : χ a x = sgn (decide ((a ∩ x).card % 2 = 1)) := by
    have hp : χ a x = (-1 : ℤ) ^ (a ∩ x).card := by
      simp [χ, bit, Finset.prod_ite, Finset.filter_mem_eq_inter]
    rw [hp]
    by_cases h : (a ∩ x).card % 2 = 1
    · simpa [sgn, h] using (Odd.neg_one_pow (α := ℤ) (Nat.odd_iff.mpr h))
    · have hz : (a ∩ x).card % 2 = 0 := by omega
      simpa [sgn, h] using (Even.neg_one_pow (α := ℤ) (Nat.even_iff.mpr hz))
  have hcard : D.card = 8 := by decide
  have orth (x z : V) (hx : x ∈ F) (hz : z ∈ F) :
      (∑ a ∈ D.powerset, χ a x * χ a z) = if x = z then (256 : ℤ) else 0 := by
    calc
      _ = ∏ i ∈ D, (1 + bit i x * bit i z) := by
        rw [Finset.prod_one_add]
        simp only [χ, Finset.prod_mul_distrib]
      _ = _ := by
        by_cases heq : x = z
        · subst z
          have hbit (i : Fin 12) : 1 + bit i x * bit i x = 2 := by
            by_cases hi : i ∈ x <;> norm_num [bit, hi]
          simp [hbit, hcard]
        · rw [if_neg heq]
          have hdiff : ∃ i ∈ D, ¬ (i ∈ x ↔ i ∈ z) := by
            by_contra! hagree
            apply heq
            apply Finset.ext
            intro i
            by_cases hi : i ∈ Y
            · exact iff_of_true ((Finset.mem_filter.mp hx).2 hi) ((Finset.mem_filter.mp hz).2 hi)
            · exact hagree i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
          obtain ⟨i, hi, hd⟩ := hdiff
          apply Finset.prod_eq_zero hi
          by_cases hix : i ∈ x <;> by_cases hiz : i ∈ z <;> norm_num [bit, hix, hiz] at hd ⊢
  let h (x : V) : ℤ := if g x then sgn (f x) else 0
  let d (a : V) : ℤ := ∑ x ∈ F, h x * χ a x
  have point : ∀ b c t : Bool, sgn (Bool.xor b t) - sgn (Bool.xor c t) =
      2 * ((if Bool.xor b c then sgn b else 0) * sgn t) := by decide
  have gap (a : V) : W f a - W k a = 2 * d a := by
    let t (x : V) := decide ((a ∩ x).card % 2 = 1)
    change (∑ x : V, sgn (Bool.xor (f x) (t x))) - (∑ x : V, sgn (Bool.xor (k x) (t x))) = _
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ x : V, 2 * (h x * χ a x) := by
        apply Finset.sum_congr rfl
        intro x _
        simpa only [h, he x, hχ, t] using point (f x) (k x) (t x)
      _ = ∑ x ∈ F, 2 * (h x * χ a x) := by
        symm
        apply Finset.sum_subset (Finset.subset_univ F)
        intro x _ hx
        simp [h, ho x hx]
      _ = _ := (Finset.mul_sum _ _ _).symm
  have inv (x : V) (hx : x ∈ F) :
      (∑ a ∈ D.powerset, χ a x * d a) = 256 * h x := by
    calc
      _ = ∑ z ∈ F, (∑ a ∈ D.powerset, χ a x * χ a z) * h z := by
        simp only [d, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro z _
        apply Finset.sum_congr rfl
        intro a _
        ring
      _ = ∑ z ∈ F, (if x = z then (256 : ℤ) else 0) * h z := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [orth x z hx hz]
      _ = _ := by simp [ite_mul, hx]
  have adj (j : V → ℤ) : (∑ a ∈ D.powerset, d a * j a) =
      ∑ x ∈ F, h x * (∑ a ∈ D.powerset, χ a x * j a) := by
    simp only [d, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have energy : (∑ a ∈ D.powerset, d a * d a) =
      256 * ∑ x ∈ F, (if g x then (1 : ℤ) else 0) := by
    calc
      _ = ∑ x ∈ F, h x * (∑ a ∈ D.powerset, χ a x * d a) := adj d
      _ = ∑ x ∈ F, 256 * (if g x then (1 : ℤ) else 0) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [inv x hx]
        cases hg : g x <;> cases hp : f x <;> norm_num [h, sgn, hg, hp]
      _ = _ := (Finset.mul_sum _ _ _).symm
  have sq (u v t : ℤ) (hu : |u| = 64) (hv : |v| = 64) (ht : u - v = 2 * t) :
      (4096 : ℤ) ∣ t * t := by
    have hn : (0 : ℤ) ≤ 64 := by decide
    have hd : (64 : ℤ) ∣ t := by
      rcases (abs_eq hn).mp hu with p | p <;> rcases (abs_eq hn).mp hv with q | q <;> omega
    exact mul_dvd_mul hd hd
  have hd : (4096 : ℤ) ∣ ∑ a ∈ D.powerset, d a * d a :=
    Finset.dvd_sum (fun a _ => sq (W f a) (W k a) (d a) (hf a) (hk a) (gap a))
  rw [energy] at hd
  obtain ⟨q, hq⟩ := hd
  exact ⟨q, by linarith only [hq]⟩

theorem p9e7ad6d2fa_tally_3c0097e8 : (
  ∀ s : Finset (Fin 4), (Finset.univ.sum (fun c : Finset (Fin 4) => if decide ((c ∩ s).card % 2 = 1) then (1 : ℤ) else 0)) = if s = ∅ then (0 : ℤ) else 8
) :=
by
  decide

theorem p9e7ad6d2fa_target : (
  ∃ m : ℕ, 0 < m ∧
    (let V : Type := Finset (Fin (2 * m))
     let bent : (V → Bool) → Prop := fun (f : V → Bool) =>
       ∀ a : V,
         abs (Finset.univ.sum (fun x : V =>
           if Bool.xor (f x) (decide (Finset.card (a ∩ x) % 2 = 1))
           then (-1 : ℤ) else 1)) = (2 : ℤ) ^ m
     ∃ g : V → Bool,
       (∀ S : V, m < Finset.card S →
         ((Finset.powerset S).filter (fun T : V => g T = true)).card % 2 = 0) ∧
       ∀ f₁ f₂ : V → Bool, bent f₁ → bent f₂ →
         ∃ x : V, g x ≠ Bool.xor (f₁ x) (f₂ x))
) :=
by
  refine ⟨6, by decide, ?_⟩
  let V := Finset (Fin 12)
  let C := Finset (Fin 4)
  let Y : V := {0, 1, 2, 3}
  let F : Finset V := Finset.univ.filter (fun x : V => Y ⊆ x)
  let L : Fin 4 → Fin 12 := ![4, 5, 6, 7]
  let R : Fin 4 → Fin 12 := ![8, 9, 10, 11]
  let A (x : V) : C := Finset.univ.filter (fun i : Fin 4 => L i ∈ x ∧ R i ∈ x)
  let G (c : C) (x : V) := if Y ⊆ x then decide ((c ∩ A x).card % 2 = 1) else false
  let w (c : C) : ℤ := F.sum (fun x => if G c x then 1 else 0)
  have total : (F.sum (fun x => if A x = ∅ then (0 : ℤ) else 8)) = 1400 := by
    decide
  have allw : (Finset.univ.sum w) = 1400 := by
    change (∑ c : C, ∑ x ∈ F, (if G c x then (1 : ℤ) else 0)) = _
    rw [Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl ?_) total
    intro x hx
    have hy : Y ⊆ x := (Finset.mem_filter.mp hx).2
    simpa only [G, if_pos hy] using p9e7ad6d2fa_tally_3c0097e8 (A x)
  have miss : ∃ c : C, ¬ (16 : ℤ) ∣ w c := by
    by_contra! h
    have d : (16 : ℤ) ∣ Finset.univ.sum w := Finset.dvd_sum (fun c _ => h c)
    rw [allw] at d
    exact (by decide : ¬ (16 : ℤ) ∣ 1400) d
  obtain ⟨c, hc⟩ := miss
  refine ⟨G c, p9e7ad6d2fa_coef_e66ed1c4 c, ?_⟩
  intro f k hf hk
  by_contra! h
  apply hc
  apply p9e7ad6d2fa_slice_c31be6eb (G c) f k _ hf hk h
  intro x hx
  have hy : ¬ Y ⊆ x := fun hY => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY⟩)
  simp [G, hy]
#print axioms p9e7ad6d2fa_target
example : (
  ∃ m : ℕ, 0 < m ∧
    (let V : Type := Finset (Fin (2 * m))
     let bent : (V → Bool) → Prop := fun (f : V → Bool) =>
       ∀ a : V,
         abs (Finset.univ.sum (fun x : V =>
           if Bool.xor (f x) (decide (Finset.card (a ∩ x) % 2 = 1))
           then (-1 : ℤ) else 1)) = (2 : ℤ) ^ m
     ∃ g : V → Bool,
       (∀ S : V, m < Finset.card S →
         ((Finset.powerset S).filter (fun T : V => g T = true)).card % 2 = 0) ∧
       ∀ f₁ f₂ : V → Bool, bent f₁ → bent f₂ →
         ∃ x : V, g x ≠ Bool.xor (f₁ x) (f₂ x))
) := @p9e7ad6d2fa_target
run_cmd do
  let info ← Lean.getConstInfo ``p9e7ad6d2fa_target
  let deps := info.getUsedConstantsAsSet.toList.map toString
  Lean.logInfo ("PSF_DEPS=" ++ String.intercalate "|" deps)

end CryptographyReproduction.PSF
