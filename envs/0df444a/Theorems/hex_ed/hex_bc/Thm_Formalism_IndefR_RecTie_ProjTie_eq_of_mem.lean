-- Prove2me | Theorems.hex_ed.hex_bc.Thm_Formalism_IndefR_RecTie_ProjTie_eq_of_mem
-- name    : Formalism.IndefR.RecTie.ProjTie.eq_of_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:01:46.463138+00:00
-- url     : https://prove2.me/theorems/edbcdb0c-7c87-59f1-aa67-dce70f389fe3
-- title:
--   Proj Tie: eq of mem
-- statement:
--   The Proj Tie construction uses the eq of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RecTie.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RecTie.lean#L26-L31

import Definitions.hex_a4.hex_7f.Def_Formalism_LocalToGlobal_IndefiniteReal_OrthogonalComplementCharacterisation
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_bc.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_GramCEqTranspose
import Definitions.hex_91.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_RecTie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix IsDedekindDomain NumberField
open Formalism.L2.Theta
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.RecTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] {N : Type*} [AddCommGroup N] [Module ℂ N]

theorem Formalism.IndefR.RecTie.ProjTie.eq_of_mem {Y : Type*} {C : Submodule ℂ N} {ip : N → N → ℂ} {j : X ≃ₗ[ℂ] C} {f : Y → X} {g : Y → N}
    (hH : HilbTie C ip j) (hP : ProjTie C ip j f g) (y : Y) (hy : g y ∈ C) : ((j (f y) : C) : N) = g y := by sorry
