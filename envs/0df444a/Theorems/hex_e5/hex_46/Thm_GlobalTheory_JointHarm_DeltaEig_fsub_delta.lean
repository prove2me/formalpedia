-- Prove2me | Theorems.hex_e5.hex_46.Thm_GlobalTheory_JointHarm_DeltaEig_fsub_delta
-- name    : GlobalTheory.JointHarm.DeltaEig.fsub_delta
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:46:40.405714+00:00
-- url     : https://prove2.me/theorems/e5463e4d-87af-5e34-adeb-ddb83ee17cdb
-- title:
--   Delta Eig: fsub delta
-- statement:
--   The Delta Eig construction uses the fsub delta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FsubMinorMinus.lean#L234-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FsubMinorMinus.lean#L234-L251

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.DeltaEig
variable {D : D7} {m n : ℕ}

theorem GlobalTheory.JointHarm.DeltaEig.fsub_delta : ∀ (D : D7) (m n : ℕ) (ε : D.what₂.Tau → Fin m → Bool) (p q : D.what₂.Tau → ℕ) (ap am : D.what₂.Tau → ℕ → ℕ), m ≤ n → (∀ τ, p τ + q τ = m) → (∀ τ a, ε τ a = decide ((a : ℕ) < p τ)) → (∀ τ a b, a ≤ b → b < p τ → ap τ b ≤ ap τ a) → (∀ τ a b, a ≤ b → b < q τ → am τ b ≤ am τ a) → ∀ (k : D.what₂.Tau → Matrix (Fin m) (Fin m) ℂ) (u : D.what₂.Tau → Matrix (Fin n) (Fin n) ℂ), (∀ τ, k τ ∈ GlobalTheory.Dec.KC (ε τ)) → (∀ τ a b, k τ a b ≠ 0 → ((b : ℕ) < p τ → a ≤ b) ∧ (p τ ≤ (b : ℕ) → b ≤ a)) → (∀ τ, IsUnit (u τ) ∧ GlobalTheory.Dec.IsLo (u τ)) → fsub ε k u (delta p q ap am : PolF D m n) = (∏ τ, (∏ a : Fin m, k τ a a ^ (if (a : ℕ) < p τ then (ap τ a : ℤ) else -(am τ (a - p τ) : ℤ))) * ∏ j : Fin n, u τ j j ^ wtU (p τ) (q τ) (ap τ) (am τ) 0 j) • (delta p q ap am : PolF D m n) := by sorry
