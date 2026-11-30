-- Prove2me | Theorems.hex_f8.hex_61.Thm_GlobalTheory_SumWCompare_conclusion_iff
-- name    : GlobalTheory.SumWCompare.conclusion_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:15:37.668039+00:00
-- url     : https://prove2.me/theorems/f86108fd-38d3-5f52-ab77-e54e53ad0ef3
-- title:
--   Sum WCompare: conclusion iff
-- statement:
--   The Sum WCompare construction uses the conclusion iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumWIffGoodFormsOrthSum.lean#L300-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumWIffGoodFormsOrthSum.lean#L300-L320

import Mathlib
import Definitions.hex_72.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodIdempotentBadPlaces
import Definitions.hex_a0.hex_0d.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GoodReductionModelReading
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_37.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumWIffGoodFormsOrthSum
import Theorems.hex_9c.hex_a7.Thm_Formalism_L2_DIV_mem_primesOf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta
open Formalism.IndefR Formalism.IndefR.Mult
open Formalism.L2.DIV (Pl kP primesOf IsTypeDatum G0 IsGenericPsi mem_primesOf)
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.SumWCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters.factPrime
variable {D : D7}

theorem GlobalTheory.SumWCompare.conclusion_iff (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
    {pb : Fin 2 → 𝓞 D.host.E} (h : IsTypeDatum D.host.g pb) (pl : LevelCuspCharacters.Sq D.host ≃ ↥(GoodIdempotentBadPlaces.typePl pb))
    (red : ∀ v : LevelCuspCharacters.Sq D.host, kP (pl v).1 ≃+* ZMod (D.host.g v.1))
    (om : ∀ i : Fin 2, (ZMod (D.host.g i))ˣ →* ℂˣ) (ψ : ∀ w : Pl D.host.E, AddChar (kP w) ℂ)
    (hm : (D.sp.W D.R.m).rank = D.R.r) (Mm : GoodReductionModelReading.ModelW D D.R.m) (βm : GL (Fin (D.sp.W D.R.m).rank) (Lev.EAf D))
    (j : ℕ) (hj : (D.sp.W j).rank = D.R.r) (M : GoodReductionModelReading.ModelW D j) (β : GL (Fin (D.sp.W j).rank) (Lev.EAf D)) :
    GoodReductionModelReading.IsOrthSum (GoodReductionModelReading.PetOrth M) (GoodReductionModelReading.goodW θ j hj M β ψ pl red om)
        (GoodReductionModelReading.partW θ j hj M β ψ pl red om (GoodIdempotentBadPlaces.badPl D))
        (GoodReductionModelReading.occursW θ D.R.m hm Mm βm ψ pl red om (GoodIdempotentBadPlaces.badPl D)) ↔
      GoodIdempotentBadPlaces.IsOrthSum θ h om ψ j β M (GoodIdempotentBadPlaces.occurring θ h om ψ D.R.m βm Mm) := by sorry
