-- Prove2me | Theorems.hex_e0.hex_c2.Thm_GlobalTheory_Core_Rk_GraphGram_norm_det_sq_mul_gram
-- name    : GlobalTheory.Core.Rk.GraphGram.norm_det_sq_mul_gram
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:03:16.320882+00:00
-- url     : https://prove2.me/theorems/e0c2bf70-ef43-57b6-976a-2aa8ed1ffbbc
-- title:
--   Graph Gram: norm det sq mul gram
-- statement:
--   The Graph Gram construction uses the norm det sq mul gram property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelStabilizerArch.lean#L19-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SiegelStabilizerArch.lean#L19-L62

import Mathlib
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame
import Definitions.hex_81.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceRealPlace
import Definitions.hex_93.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoublingHeightAtRealPlaceLeOne
import Definitions.hex_e1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SiegelStabilizerArch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal TensorProduct ComplexOrder
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open Formalism.UG GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.IP GlobalTheory.Core.Rk.HgtArch
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.GraphGram
open Matrix
variable {n : ℕ}

theorem GlobalTheory.Core.Rk.GraphGram.norm_det_sq_mul_gram (a Z c cinv h : Matrix (Fin n) (Fin n) ℂ) (hcc : c * cinv = 1) (hZ : ‖Z.det‖ = 1)
    (hWh : c * Z * cinv * h = 1)
    (e0 : (Z * a)ᴴ * (cᴴ * c) * (Z * a) + aᴴ * (cᴴ * c) * a = cᴴ * c + cᴴ * c) :
    ‖a.det‖ ^ 2 * ‖((2 : ℂ)⁻¹ • (1 + h * hᴴ)).det‖ = 1 := by sorry
