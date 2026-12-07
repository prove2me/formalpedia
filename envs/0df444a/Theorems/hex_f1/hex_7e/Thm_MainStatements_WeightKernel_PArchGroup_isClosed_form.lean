-- Prove2me | Theorems.hex_f1.hex_7e.Thm_MainStatements_WeightKernel_PArchGroup_isClosed_form
-- name    : MainStatements.WeightKernel.PArchGroup.isClosed_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:28:58.392397+00:00
-- url     : https://prove2.me/theorems/f17e44a6-fa65-55c6-a0a6-f23d7b0453ee
-- title:
--   PArch Group: is Closed form
-- statement:
--   The PArch Group construction uses the is Closed form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PArchGroup.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/LimitMultiplicityWeights/RegularClassIntegrals/PArchGroup.lean#L27-L30

import Definitions.hex_43.hex_f7.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_ArchUnimod
import Definitions.hex_c1.hex_ad.Def_Development_WeilBound_RepresentationTheoryGL_LimitMultiplicityWeights_RegularClassIntegrals_PArchGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData NoFixed)
open GlobalTheory.TrMult GlobalTheory.TruncKer
open Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open MainStatements MainStatements.WeightKernel MainStatements.WeightKernel.PArchGroup

theorem MainStatements.WeightKernel.PArchGroup.isClosed_form {n : ℕ} (J : Matrix (Fin n) (Fin n) ℂ) :
    IsClosed {M : Matrix (Fin n) (Fin n) ℂ | Mᴴ * J * M = J} := by sorry
