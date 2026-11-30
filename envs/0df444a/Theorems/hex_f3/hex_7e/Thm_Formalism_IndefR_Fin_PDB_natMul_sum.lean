-- Prove2me | Theorems.hex_f3.hex_7e.Thm_Formalism_IndefR_Fin_PDB_natMul_sum
-- name    : Formalism.IndefR.Fin.PDB.natMul_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:08:55.0438+00:00
-- url     : https://prove2.me/theorems/f37eab00-7416-5f01-904a-371e72b257fc
-- title:
--   PDB: nat Mul sum
-- statement:
--   The PDB construction uses the nat Mul sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceDualB.lean#L206-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/PlaceDualB.lean#L206-L209

import Definitions.hex_b4.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualBSt
import Definitions.hex_d5.hex_aa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherLast
import Definitions.hex_f4.hex_39.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceDualB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.PDB
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {S T : HSp D} {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)}
  {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}

theorem Formalism.IndefR.Fin.PDB.natMul_sum {A ι : Type*} [AddCommGroup A] {L : AddSubgroup A} (s : Finset ι) (f : ι → A)
    (h : ∀ i ∈ s, ∃ k : ℕ, 0 < k ∧ k • f i ∈ L) : ∃ k : ℕ, 0 < k ∧ k • (∑ i ∈ s, f i) ∈ L := by sorry
