-- Prove2me | Theorems.hex_f5.hex_82.Thm_GlobalTheory_StringDecomp_spehLoc_eq
-- name    : GlobalTheory.StringDecomp.spehLoc_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:24:19.305842+00:00
-- url     : https://prove2.me/theorems/f5829e46-4961-57dd-9d56-c6fb632acc83
-- title:
--   String Decomp: speh Loc eq
-- statement:
--   The String Decomp construction uses the speh Loc eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SixthDecomposition.lean#L195-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SixthDecomposition.lean#L195-L200

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_5e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AwayRepIsoLoc
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyEqOfEqOnDense
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGalois
import Definitions.hex_48.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SixthDecomposition
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_32.hex_45.Thm_GlobalTheory_TameLabels_spehLoc_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.StringDecomp
open Formalism.MainNotions.SumRepresentations.At Topology
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}

theorem GlobalTheory.StringDecomp.spehLoc_eq (p : Part A.CG) (w : PlE H) :
    spehLoc N A p w = (List.range p.d).foldr (fun (k : ℕ) acc =>
      A.lpSum (A.lpTw (A.locG p.π w) (((p.d : ℝ) - 1) / 2 - (k : ℝ))) acc) (A.lpZero w) := by sorry
