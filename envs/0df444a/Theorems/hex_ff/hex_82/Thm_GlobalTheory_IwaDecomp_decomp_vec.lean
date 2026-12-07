-- Prove2me | Theorems.hex_ff.hex_82.Thm_GlobalTheory_IwaDecomp_decomp_vec
-- name    : GlobalTheory.IwaDecomp.decomp_vec
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:14:16.349487+00:00
-- url     : https://prove2.me/theorems/ff824577-4780-5f20-8c31-5258e7a3f5bb
-- title:
--   Iwa Decomp: decomp vec
-- statement:
--   The Iwa Decomp construction uses the decomp vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore.lean#L113-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore.lean#L113-L117

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_c4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IwaDecomp
variable {D : D7}

theorem GlobalTheory.IwaDecomp.decomp_vec {S S₀ : HSp D} {ρ : ℕ} (d : HypDec S S₀ ρ) (z : Fin S.rank → AE D) :
    z = d.jX *ᵥ (d.pX *ᵥ z) + d.j0 *ᵥ (d.p0 *ᵥ z) + d.jY *ᵥ (d.pY *ᵥ z) := by sorry
