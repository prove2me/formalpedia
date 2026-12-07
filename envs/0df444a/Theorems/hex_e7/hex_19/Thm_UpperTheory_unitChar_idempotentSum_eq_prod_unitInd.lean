-- Prove2me | Theorems.hex_e7.hex_19.Thm_UpperTheory_unitChar_idempotentSum_eq_prod_unitInd
-- name    : UpperTheory.unitChar_idempotentSum_eq_prod_unitInd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:26:10.108483+00:00
-- url     : https://prove2.me/theorems/e7193ac8-8f46-5da0-9dbd-7ab548b9f851
-- title:
--   Upper Theory: unit Char idempotent Sum eq prod unit Ind
-- statement:
--   The Upper Theory construction uses the unit Char idempotent Sum eq prod unit Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnitCharIdempotentSumEqProdUnitInd.lean#L63-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnitCharIdempotentSumEqProdUnitInd.lean#L63-L130

import Mathlib
import Definitions.hex_7b.hex_a2.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ComplEquivEvW
import Definitions.hex_99.hex_51.Def_Development_AutomorphicArithmetic_DivisorFrames_UnitCharIdempotentSumEqProdUnitInd
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels ComplexConjugate
open GlobalTheory.FunObj GlobalTheory.StdFrames GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.SplitTie
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW chrW)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.unitChar_idempotentSum_eq_prod_unitInd :
    ∀ (D : D7) (ε : AE D) (Pw : Finset (Pl D.host.E)), IsIdemSum ε Pw → ∀ (ι : Type) [Fintype ι] (pl : ι → Pl D.host.F)
        (τ : ∀ i, D.host.E →ₐ[D.host.F] Fv D.host.F (pl i)), (∀ w, w ∈ Pw ↔ ∃ i, splitPrime (τ i) = w) →
        Function.Injective (fun i => splitPrime (τ i)) → ∀ (ν : (AE D)ˣ →* Circle) (n : ℕ) (N : Matrix (Fin n) (Fin n) (Lev.EAf D)),
          (∀ i, GlobalTheory.BotMatch.evW (τ i) N.det ∈ 𝒪[Fv D.host.F (pl i)]) →
          GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle.unitChar ν ε N = ∏ i, GlobalTheory.StdPairCone.unitInd (chrW ν (τ i)) (GlobalTheory.BotMatch.evW (τ i) N.det) := by sorry
