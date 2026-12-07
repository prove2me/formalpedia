-- Prove2me | Theorems.hex_df.hex_fb.Thm_Formalism_BasicNotions_CmpTie_Incl_isCrisDRA_toBdRPlus_iff
-- name    : Formalism.BasicNotions.CmpTie.Incl.isCrisDRA_toBdRPlus_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:45:58.666538+00:00
-- url     : https://prove2.me/theorems/dffbb9f9-6921-5ec2-9072-6387ad800f9f
-- title:
--   Incl: is Cris DRA to Bd RPlus iff
-- statement:
--   The Incl construction uses the is Cris DRA to Bd RPlus iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/IsCrisDRAToBdRPlusIff.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/IsCrisDRAToBdRPlusIff.lean#L14-L25

import Definitions.hex_1d.hex_c6.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_IsCrisDRAIff
import Definitions.hex_9c.hex_f5.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Comparison
import Definitions.hex_99.hex_6a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_IsCrisDRAToBdRPlusIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie Formalism.BasicNotions.CmpTie.Incl
open Reformulated.AutPerF
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (Ideal.span {(p : R)}) R] [IsDomain R] [ValuationRing R] [CharZero R]
  [IsAlgClosed (FractionRing R)]

theorem Formalism.BasicNotions.CmpTie.Incl.isCrisDRA_toBdRPlus_iff (f : Bcris p R →+* BdR p R) :
    IsCrisDRA (Acris.toBdRPlus p R) f ↔ f = Bcris.toBdR p R := by sorry
