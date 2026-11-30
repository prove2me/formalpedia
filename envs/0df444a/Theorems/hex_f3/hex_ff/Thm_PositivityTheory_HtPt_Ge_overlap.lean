-- Prove2me | Theorems.hex_f3.hex_ff.Thm_PositivityTheory_HtPt_Ge_overlap
-- name    : PositivityTheory.HtPt.Ge.overlap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:47:32.456126+00:00
-- url     : https://prove2.me/theorems/f3ff77b4-ad86-51a2-aeb8-725709b1f003
-- title:
--   Ge: overlap
-- statement:
--   The Ge construction uses the overlap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FrameExpandLoc.lean#L103-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FrameExpandLoc.lean#L103-L283

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_93.hex_f9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CoefMemDual
import Definitions.hex_18.hex_7d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FrameExpandLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct Filter
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ge
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {B : Subalgebra o Ω} {u : Ω} {hu : u ∈ B}
  {E : Type} [Field E] [NumberField E] {c : E ≃+* E} {p R N : ℕ} {V : Type} [AddCommGroup V] [Module Ω V]

theorem PositivityTheory.HtPt.Ge.overlap [CharZero Ω] [Fact p.Prime] [IsFractionRing B Ω] (hc : ∀ x, c (c x) = x) (hu0 : u ≠ 0)
    {A : Subalgebra o Ω} (hAL : ∀ a ∈ A, a ∈ loc B u hu)
    (DA : HTChart A Ω c p R N V) (DB : HTChart B Ω c p R N V) {σ : E →+* Ω} {m j k : ℕ} (hm : m ≤ R)
    (hσ : ∀ a : 𝓞 E, σ (a : E) ∈ B) (dA : A) (dB : B) (hd : (dA : Ω) = dB) (hdB : GeneratesDiff σ dB)
    (hρ : DA.ρΩ = DB.ρΩ) (he : DA.e = DB.e)
    (hM : ∀ x ∈ DA.omHT σ, ∃ n : ℕ, u ^ n • x ∈ DB.omHT σ)
    (hW : ∀ x ∈ DB.omHT (σ.comp c.toRingHom), ∃ n : ℕ, u⁻¹ ^ n • x ∈ DA.omHT (σ.comp c.toRingHom))
    (hh : ∀ (σ' : E →+* Ω) x, ∃ n : ℕ, ∃ z ∈ DB.omHT σ',
      u ^ n • eigProj DB.ρΩ σ' (DA.h x - DB.h x) = ((p : Ω) ^ m) • z)
    {iA : Module.Dual A (DA.omHT (σ.comp c.toRingHom)) →ₗ[A] (Fin N → A)}
    {iB : Module.Dual B (DB.omHT (σ.comp c.toRingHom)) →ₗ[B] (Fin N → B)}
    (hiA : DA.IsDualMap σ dA m iA) (hiB : DB.IsDualMap σ dB m iB) (hex : DB.ExactMod σ m iB)
    {WA : Basis (Fin j) A (Module.Dual A (DA.omHT (σ.comp c.toRingHom)))} {MA : Basis (Fin k) A (DA.omHT σ)}
    {WB : Basis (Fin j) B (Module.Dual B (DB.omHT (σ.comp c.toRingHom)))} {MB : Basis (Fin k) B (DB.omHT σ)}
    {gA : Matrix (Fin N) (Fin j ⊕ Fin k) A} {gB : Matrix (Fin N) (Fin j ⊕ Fin k) B}
    (hgA : DA.IsFrame σ m iA WA MA gA) (hgB : DB.IsFrame σ m iB WB MB gB)
    (φA φB : Fin j → Dual Ω V) (hφA : ∀ a z, (WA a z : Ω) = φA a z) (hφB : ∀ a z, (WB a z : Ω) = φB a z)
    (T : Matrix (Fin j) (Fin j) Ω) (hT : ∀ a, φA a = ∑ a', T a' a • φB a')
    (S : Matrix (Fin k) (Fin k) Ω) (hS : ∀ a, (MA a : V) = ∑ a', S a' a • (MB a' : V)) :
    ∃ (X : Matrix (Fin j) (Fin k) Ω) (Z : Matrix (Fin N) (Fin j ⊕ Fin k) Ω),
      (∀ a b, Matrix.fromBlocks T X 0 S a b ∈ loc B u hu) ∧ (∀ a b, Z a b ∈ loc B u hu) ∧
      gA.map (fun a => (a : Ω)) = gB.map (fun a => (a : Ω)) * Matrix.fromBlocks T X 0 S + ((p : Ω) ^ m) • Z := by sorry
