-- Prove2me | Theorems.hex_ef.hex_eb.Thm_Formalism_L2_Pj_QAt_hcomp
-- name    : Formalism.L2.Pj.QAt.hcomp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T20:59:49.316345+00:00
-- url     : https://prove2.me/theorems/efeb3ff8-e688-50f7-9bee-22f0fc6c9f7d
-- title:
--   QAt: hcomp
-- statement:
--   The QAt construction uses the hcomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/MaximalCuspKernels/LinOfPoly.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ArchimedeanQuadraticData/MaximalCuspKernels/LinOfPoly.lean#L75-L78

import Definitions.hex_40.hex_b7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_KerExistsStatement
import Definitions.hex_47.hex_78.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_ArcWitnessExistence_PolyFr
import Definitions.hex_dc.hex_65.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_LinOfPoly
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.QAt
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
variable {D : D7} {T : Core D}

theorem Formalism.L2.Pj.QAt.hcomp (j : ℕ) (K₁ : Type) [Field K₁] [Algebra T.Q.c.F K₁] (a : T.Q.c.F) :
    algebraMap T.Q.c.F (ArcS (T.Q.Dw j) K₁) a =
      algebraMap (MvPolynomial (ArcLt (T.Q.Dw j)) (LaurentSeries K₁)) (ArcS (T.Q.Dw j) K₁)
        (algebraMap T.Q.c.F (MvPolynomial (ArcLt (T.Q.Dw j)) (LaurentSeries K₁)) a) := by sorry
