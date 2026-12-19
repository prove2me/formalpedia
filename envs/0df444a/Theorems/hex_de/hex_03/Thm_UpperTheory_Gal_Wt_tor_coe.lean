-- Prove2me | Theorems.hex_de.hex_03.Thm_UpperTheory_Gal_Wt_tor_coe
-- name    : UpperTheory.Gal.Wt.tor_coe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T01:55:28.055947+00:00
-- url     : https://prove2.me/theorems/de03fb06-0283-5e19-b53c-331d6193a505
-- title:
--   Wt: tor coe
-- statement:
--   The Wt construction uses the tor coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/WeightCharacters/FamOfApply.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/WeightCharacters/FamOfApply.lean#L23-L28

import Definitions.hex_4b.hex_16.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CongruenceOddLevel_WtDefs
import Definitions.hex_e3.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_WeightCharacters_FamOfApply
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_d4.hex_74.Thm_GlobalTheory_IsLogBounded_diagonal
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.DefU GlobalTheory.Branching
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Wt

theorem UpperTheory.Gal.Wt.tor_coe (a k : ℕ) (z : Circle) : ((tor a k z : GL (Fin a) ℂ) : Matrix (Fin a) (Fin a) ℂ) =
    Matrix.diagonal fun i => if i.val < k then (z : ℂ) else 1 := by sorry
