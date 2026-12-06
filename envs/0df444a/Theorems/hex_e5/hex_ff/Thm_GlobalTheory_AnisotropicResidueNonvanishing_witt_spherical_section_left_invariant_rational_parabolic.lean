-- Prove2me | Theorems.hex_e5.hex_ff.Thm_GlobalTheory_AnisotropicResidueNonvanishing_witt_spherical_section_left_invariant_rational_parabolic
-- name    : GlobalTheory.AnisotropicResidueNonvanishing.witt_spherical_section_left_invariant_rational_parabolic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T18:47:02.928983+00:00
-- url     : https://prove2.me/theorems/e5ff4e3f-5767-52cb-974f-2db79a05b8d5
-- title:
--   Anisotropic Residue Nonvanishing: witt spherical section left invariant rational parabolic
-- statement:
--   The Anisotropic Residue Nonvanishing construction uses the witt spherical section left invariant rational parabolic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AnisotropicRankZero/WittSphericalSectionLeftInvariantRationalParabol.lean#L37-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/AnisotropicRankZero/WittSphericalSectionLeftInvariantRationalParabol.lean#L37-L45

import Mathlib
import Definitions.hex_bb.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinResidue_55541319c20c5c51
import Definitions.hex_bc.hex_ae.Def_Development_AbelianVarietyTheory_Counterexamples_AnisotropicRankZero_WittSphericalSectionLeftInvariantRationalParabol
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
open scoped Matrix NNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AnisotropicResidueNonvanishing
variable {D : D7} {V V₀ : HSp D} {r : ℕ} (d : HypDec V V₀ r)

theorem GlobalTheory.AnisotropicResidueNonvanishing.witt_spherical_section_left_invariant_rational_parabolic (l : Lvl V) (hl : l.Good) (h : HasIw d l.K) (s : ℂ) :
    LeftInv (stab d ⊓ GQ V) (sphericalSectionIwasawa d l.K s) := by sorry
