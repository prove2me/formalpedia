-- Prove2me | Theorems.hex_e5.hex_d6.Thm_P2M_GlobalTheory_T_capDeg_divP_eq_fibreDeg__3dae66e5f5ad
-- name    : P2M_GlobalTheory_T_capDeg_divP_eq_fibreDeg__3dae66e5f5ad
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:28:35.429518+00:00
-- url     : https://prove2.me/theorems/e5d60cdb-f612-5730-9664-f42f0d11d7c7
-- title:
--   P2 M Global Theory T cap Deg div P eq fibre Deg  3dae66e5f5ad: P2 M Global Theory T cap Deg div P eq fibre Deg  3dae66e5f5ad
-- statement:
--   The P2 M Global Theory T cap Deg div P eq fibre Deg  3dae66e5f5ad construction uses the P2 M Global Theory T cap Deg div P eq fibre Deg  3dae66e5f5ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFiniteLengthOfIsTorsion.lean#L227-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsFiniteLengthOfIsTorsion.lean#L227-L228

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyHomologyEquiv
import Definitions.hex_fc.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFiniteLengthOfIsTorsion
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Pointwise TensorProduct

theorem P2M_GlobalTheory_T_capDeg_divP_eq_fibreDeg__3dae66e5f5ad : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O) (Q : PicSym B.X), B.capDeg_vp p (GlobalTheory.Vert.Model.toQ (B.divP p)) Q = B.toBase.fibreDeg Q := by sorry

alias «GlobalTheory».«T».«capDeg_divP_eq_fibreDeg'» := P2M_GlobalTheory_T_capDeg_divP_eq_fibreDeg__3dae66e5f5ad
