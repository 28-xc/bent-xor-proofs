import Mathlib

set_option autoImplicit false

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace CryptographyReproduction.PSF

theorem p4b0c61a83e_anf4_71ee96e1 : (
  let g : (Fin 8 → ZMod 2) → ZMod 2 := fun x =>
    x 6 * x 7 * (x 0 * x 1 + x 2 * x 3 + x 4 * x 5)
  ∀ S : Finset (Fin 8), 4 < S.card →
    S.powerset.sum (fun T => g (fun i => if i ∈ T then 1 else 0)) = 0
) :=
by
  decide +kernel

theorem p4b0c61a83e_gap32_f0b9c671 : (
  ∀ u v : ℤ, u.natAbs = 16 → v.natAbs = 16 → (32 : ℤ) ∣ u - v
) :=
by
  intro u v hu hv
  have hs (z : ℤ) (hz : z.natAbs = 16) : z = 16 ∨ z = -16 := by
    cases z with
    | ofNat k =>
      change k = 16 at hz
      subst k
      decide
    | negSucc k =>
      change k + 1 = 16 at hz
      have hk : k = 15 := by omega
      subst k
      decide
  rcases hs u hu with e | e <;>
    rcases hs v hv with d | d <;> rw [e, d] <;> decide

theorem p4b0c61a83e_peak8_0ad83deb : (
  let V : Type := Fin 8 → ZMod 2
  let ph : ZMod 2 → V → V → ℤ := fun p b x =>
    if p + (Finset.univ : Finset (Fin 8)).sum (fun i => b i * x i) = 0 then 1 else -1
  ∃ (a : Fin 10 → V) (c : Fin 10 → ℤ),
    ∀ (x : V) (p q : ZMod 2),
      x 6 * x 7 * (x 0 * x 1 + x 2 * x 3 + x 4 * x 5) = p + q →
      (Finset.univ : Finset (Fin 10)).sum (fun j => c j * (ph p (a j) x - ph q (a j) x)) =
        (if x = (fun _ : Fin 8 => (1 : ZMod 2)) then
          (if p = 0 then (16 : ℤ) else -16) else 0)
) :=
by
  refine ⟨(fun (j : Fin 10) (i : Fin 8) =>
    if j.val < 7 then (if i.val + 1 = j.val then (1 : ZMod 2) else 0)
    else (if i.val / 2 = j.val - 7 then 1 else 0)),
    (fun j : Fin 10 => if j.val < 7 then (-1 : ℤ) else 1), ?_⟩
  decide

theorem p4b0c61a83e_refutation : (
  ¬ (∀ m : ℕ, 0 < m →
    let ι : Type := Fin (2 * m)
    let V : Type := ι → ZMod 2
    let coeff : (V → ZMod 2) → Finset ι → ZMod 2 :=
      fun (g : V → ZMod 2) (S : Finset ι) =>
        S.powerset.sum (fun T : Finset ι =>
          g (fun i : ι => if i ∈ T then (1 : ZMod 2) else 0))
    let dot : V → V → ZMod 2 :=
      fun (a x : V) => (Finset.univ : Finset ι).sum (fun i : ι => a i * x i)
    let bent : (V → ZMod 2) → Prop :=
      fun (f : V → ZMod 2) =>
        ∀ a : V,
          Int.natAbs ((Finset.univ : Finset V).sum (fun x : V =>
            if f x + dot a x = 0 then (1 : ℤ) else (-1 : ℤ))) = (2 : ℕ) ^ m
    ∀ g : V → ZMod 2,
      (∀ S : Finset ι, m < S.card → coeff g S = 0) →
      ∃ f₁ f₂ : V → ZMod 2, bent f₁ ∧ bent f₂ ∧ (∀ x : V, g x = f₁ x + f₂ x))
) :=
by
  intro H
  let V : Type := Fin 8 → ZMod 2
  let g (x : V) : ZMod 2 :=
    x 6 * x 7 * (x 0 * x 1 + x 2 * x 3 + x 4 * x 5)
  obtain ⟨f, h, hf, hh, he⟩ := H 4 (by decide) g p4b0c61a83e_anf4_71ee96e1
  obtain ⟨a, c, hp⟩ := p4b0c61a83e_peak8_0ad83deb
  let ph (p : ZMod 2) (b x : V) : ℤ :=
    if p + (∑ i : Fin 8, b i * x i) = 0 then 1 else -1
  let w (u : V → ZMod 2) (b : V) : ℤ := ∑ x : V, ph (u x) b x
  let row (x : V) : ℤ :=
    ∑ j : Fin 10, c j * (ph (f x) (a j) x - ph (h x) (a j) x)
  let o : V := fun _ => 1
  let s (p : ZMod 2) : ℤ := if p = 0 then 16 else -16
  have hd : (32 : ℤ) ∣ ∑ j : Fin 10, c j * (w f (a j) - w h (a j)) := by
    apply Finset.dvd_sum
    intro j _
    exact dvd_mul_of_dvd_right
      (p4b0c61a83e_gap32_f0b9c671 (w f (a j)) (w h (a j)) (hf (a j)) (hh (a j))) _
  have E : (∑ j : Fin 10, c j * (w f (a j) - w h (a j))) = s (f o) := by
    calc
      _ = ∑ x : V, row x := by
        simp only [w, row, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_comm
      _ = ∑ x : V, (if x = o then s (f x) else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        exact hp x (f x) (h x) (he x)
      _ = _ := by simp
  rw [E] at hd
  have hn : ∀ p : ZMod 2, ¬ ((32 : ℤ) ∣ (if p = 0 then (16 : ℤ) else -16)) := by
    intro p
    split <;> decide
  exact hn (f o) hd
#print axioms p4b0c61a83e_refutation
example : (
  ¬ (∀ m : ℕ, 0 < m →
    let ι : Type := Fin (2 * m)
    let V : Type := ι → ZMod 2
    let coeff : (V → ZMod 2) → Finset ι → ZMod 2 :=
      fun (g : V → ZMod 2) (S : Finset ι) =>
        S.powerset.sum (fun T : Finset ι =>
          g (fun i : ι => if i ∈ T then (1 : ZMod 2) else 0))
    let dot : V → V → ZMod 2 :=
      fun (a x : V) => (Finset.univ : Finset ι).sum (fun i : ι => a i * x i)
    let bent : (V → ZMod 2) → Prop :=
      fun (f : V → ZMod 2) =>
        ∀ a : V,
          Int.natAbs ((Finset.univ : Finset V).sum (fun x : V =>
            if f x + dot a x = 0 then (1 : ℤ) else (-1 : ℤ))) = (2 : ℕ) ^ m
    ∀ g : V → ZMod 2,
      (∀ S : Finset ι, m < S.card → coeff g S = 0) →
      ∃ f₁ f₂ : V → ZMod 2, bent f₁ ∧ bent f₂ ∧ (∀ x : V, g x = f₁ x + f₂ x))
) := @p4b0c61a83e_refutation
run_cmd do
  let info ← Lean.getConstInfo ``p4b0c61a83e_refutation
  let deps := info.getUsedConstantsAsSet.toList.map toString
  Lean.logInfo ("PSF_DEPS=" ++ String.intercalate "|" deps)

end CryptographyReproduction.PSF
