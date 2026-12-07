-- Prove2me | Theorems.hex_dd.hex_77.Thm_UpperTheory_Gal_Seam_matInS
-- name    : UpperTheory.Gal.Seam.matInS
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:52:56.538808+00:00
-- url     : https://prove2.me/theorems/dd7723cd-c6c5-5100-aee5-2a540ccfe5f1
-- title:
--   Seam: mat In S
-- statement:
--   The Seam construction uses the mat In S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/MatInS.lean#L132-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/CrystallineTowers/MatInS.lean#L132-L167

import Definitions.hex_d8.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_LocTower
import Definitions.hex_57.hex_08.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_MatInS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC TensorProduct
open Formalism.BasicNotions.Loc Formalism.MainNotions.N CrystallineSemistableComparison UpperTheory.Gal.Int.Geo
open GlobalTheory.GalV (HTower Htot hop galV galTot pullTot)
open UpperTheory.Gal.Seam

theorem UpperTheory.Gal.Seam.matInS :
    GlobalTheory.GalV.VFin → PieceIn → NegVan → MatIn := by sorry
