-- Prove2me | Theorems.hex_db.hex_db.Thm_GlobalTheory_CompanionTheory_Ar_Ref_unifAll_holds
-- name    : GlobalTheory.CompanionTheory.Ar.Ref.unifAll_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:07:05.302487+00:00
-- url     : https://prove2.me/theorems/dbdb9262-26ce-53db-aa40-3ea88cd54b30
-- title:
--   Ref: unif All holds
-- statement:
--   The Ref construction uses the unif All holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsIntIffOfNatural.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsIntIffOfNatural.lean#L53-L61

import Mathlib
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_e3.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NoCommonZeroIffOfSec
import Definitions.hex_7b.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFiniteExtAllModelsUniformised
import Definitions.hex_34.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TypingsAgree
import Definitions.hex_c3.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsIntIffOfNatural
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Ref
open NumberField IsDedekindDomain IsLocalRing Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable {Xo : Moduli Dw l} {c : Coeff l}
variable (Xo c)

theorem GlobalTheory.CompanionTheory.Ar.Ref.unifAll_holds : UnifAll Xo c := by sorry
