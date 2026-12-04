-- Prove2me | Theorems.hex_ef.hex_bc.Thm_GlobalTheory_Proof_PlaceExtensionValues_rationalValuesAt_iff_pins
-- name    : GlobalTheory.Proof.PlaceExtensionValues.rationalValuesAt_iff_pins
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:56:54.454575+00:00
-- url     : https://prove2.me/theorems/efbcb4e5-9543-58c5-9d8b-90eee00c2ac0
-- title:
--   Place Extension Values: rational Values At iff pins
-- statement:
--   The Place Extension Values construction uses the rational Values At iff pins property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PlaceExtensionValues.lean#L243-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PlaceExtensionValues.lean#L243-L250

import Mathlib
import Definitions.hex_66.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_ThPinsR
import Definitions.hex_ee.hex_63.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_RationalFormValues
import Definitions.hex_7f.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TensorMapDescent
import Definitions.hex_49.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlaceExtensionValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.RationalFormValues
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.PlaceExtensionValues
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.FWT
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (i : Fin D.R.m) (t : T)
  {K' : Type} [Field K'] {σ' : K' →+* ℂ}
variable (c' : VsV D i K' →ₛₗ[σ'] (R.cV i).W)
variable {R i t c'}
variable {gramR : Matrix (Fin D.sp.X'.rank) (Fin D.sp.X'.rank) D.host.E}
  {c0R : VV D.what₂.LL (fun τ => Bridge.lamRdef (Ptw D) τ) →ₛₗ[D.what₂.embLL] R.cX.coef.W}
  {c0L : ∀ i : Fin D.R.m, VsV D i D.what₂.LL →ₛₗ[D.what₂.embLL] (R.cV i).coef.W} {jL : D.what₂.LL →+* K'}
variable (R)

theorem GlobalTheory.Proof.PlaceExtensionValues.rationalValuesAt_iff_pins : RationalValuesAt R ↔
    ∀ (i : Fin D.R.m) (K' : Type) [Field K'] (jL : D.what₂.LL →+* K') (σ' : K' →+* ℂ) (c' : VsV D i K' →ₛₗ[σ'] (R.cV i).W),
      CoefPins R i jL σ' c' → ∀ t, ValuesIn R i t c' := by sorry
