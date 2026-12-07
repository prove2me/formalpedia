-- Prove2me | Theorems.hex_e6.hex_c6.Thm_GlobalTheory_IwaPlace_BuildQ_smul_sub_one
-- name    : GlobalTheory.IwaPlace.BuildQ.smul_sub_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:16:52.598322+00:00
-- url     : https://prove2.me/theorems/e6c6e706-4a94-5480-bfd7-3de1b8357292
-- title:
--   Build Q: smul sub one
-- statement:
--   The Build Q construction uses the smul sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitarySupportedAtPlaceOfDualIsotropicFram.lean#L176-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitarySupportedAtPlaceOfDualIsotropicFram.lean#L176-L184

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_38.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitarySupportedAtPlaceOfDualIsotropicFram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
open GlobalTheory GlobalTheory.IwaPlace GlobalTheory.IwaPlace.BuildQ
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ)
set_option maxHeartbeats 1000000

theorem GlobalTheory.IwaPlace.BuildQ.smul_sub_one {ε : AE D} (M : Mx D S.rank S.rank)
    (hX : ε • (M ⬝ d.jX - d.jX) = M ⬝ d.jX - d.jX) (h0 : ε • (M ⬝ d.j0 - d.j0) = M ⬝ d.j0 - d.j0)
    (hY : ε • (M ⬝ d.jY - d.jY) = M ⬝ d.jY - d.jY) : ε • (M - 1) = M - 1 := by sorry
