-- Prove2me | Theorems.hex_de.hex_4e.Thm_Formalism_MainNotions_PrimeDegreeVariant_Drows_pos
-- name    : Formalism.MainNotions.PrimeDegreeVariant.Drows_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:37:27.141143+00:00
-- url     : https://prove2.me/theorems/de4e86f5-f5ab-5ecf-a65c-8fe84029a076
-- title:
--   Prime Degree Variant: Drows pos
-- statement:
--   The Prime Degree Variant construction uses the Drows pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean#L1462-L1480
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean#L1462-L1480

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open NumberField IsDedekindDomain
attribute [local instance] finiteLevelGroupFintype
attribute [instance] GSp.nacg GSp.ips GSp.fd
attribute [instance] Prov.nacgEE Prov.ipsEE Prov.fdEE
variable {D : D7} {X : BaseLevelRowSide D}

theorem Formalism.MainNotions.PrimeDegreeVariant.Drows_pos (Y : Prov D X) (C : ℝ) (hTt : adm3_alt Y) (hR : RowTensorMultiplicity Y) (h3 : PointsLemma Y C)
    (hδ : C * frg D ≤ 1 / 3) (h0 : RowsExistSmall X) : RowsExistSharp D := by sorry
