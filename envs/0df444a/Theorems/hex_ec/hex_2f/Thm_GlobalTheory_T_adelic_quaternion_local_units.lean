-- Prove2me | Theorems.hex_ec.hex_2f.Thm_GlobalTheory_T_adelic_quaternion_local_units
-- name    : GlobalTheory.T.adelic_quaternion_local_units
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:59:28.769237+00:00
-- url     : https://prove2.me/theorems/ec2ff8dc-415d-5cc2-b602-7aabe43369a3
-- title:
--   T: adelic quaternion local units
-- statement:
--   The T construction uses the adelic quaternion local units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicQuaternionLocalUnitsStatement.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdelicQuaternionLocalUnitsStatement.lean#L9-L12

import Mathlib
import Definitions.hex_5d.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionLocalUnits
import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_83.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionLocalUnitsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelic_quaternion_local_units : ∀ {F : Type} [Field F] [NumberField F] (d β : F) (T : Finset (Pl F)) (y : (u : Pl F) → (Q d β (Kp u))ˣ),
  ∃ Y : (Q d β (AF F))ˣ, (∀ u ∈ T, qmap (proj u) (Y : Q d β (AF F)) = y u) ∧
    ∀ u, u ∉ T → qmap (proj u) (Y : Q d β (AF F)) = 1 := by sorry
