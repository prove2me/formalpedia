-- Prove2me | Theorems.hex_f0.hex_2e.Thm_P2M_GlobalTheory_RegSch_Inhab_hE_i__43e89c156fb9
-- name    : P2M_GlobalTheory_RegSch_Inhab_hE_i__43e89c156fb9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T23:15:04.158009+00:00
-- url     : https://prove2.me/theorems/f02eba70-c3e3-51b1-9224-efbf89676af9
-- title:
--   P2 M Global Theory Reg Sch Inhab h E i  43e89c156fb9: P2 M Global Theory Reg Sch Inhab h E i  43e89c156fb9
-- statement:
--   The P2 M Global Theory Reg Sch Inhab h E i  43e89c156fb9 construction uses the P2 M Global Theory Reg Sch Inhab h E i  43e89c156fb9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualAtSumLattice.lean#L217-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsSelfDualAtSumLattice.lean#L217-L220

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.Inhab
variable {D : D7}
variable {T T' : HSp D} {t : ℕ} (d : HypDec T T' t)
variable {L' : Submodule (𝓞 D.host.E) (Fin T'.rank → D.host.E)}

theorem P2M_GlobalTheory_RegSch_Inhab_hE_i__43e89c156fb9 (x : Fin T'.rank → D.host.E) (y : Fin T.rank → D.host.E) :
    hE D.sp.cm.sig T.gram (d.i₀ *ᵥ x) y = hE D.sp.cm.sig T'.gram x (d.q0 *ᵥ y) := by sorry

alias «GlobalTheory».«RegSch».«Inhab».«hE_i₀» := P2M_GlobalTheory_RegSch_Inhab_hE_i__43e89c156fb9
