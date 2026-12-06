-- Prove2me | Theorems.hex_dc.hex_8a.Thm_GlobalTheory_T_kFiniteModule_irreducible_of_irreducible_unitaryRep
-- name    : GlobalTheory.T.kFiniteModule_irreducible_of_irreducible_unitaryRep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:12:46.678486+00:00
-- url     : https://prove2.me/theorems/dc8a106b-6f82-51ef-95f6-fe13c0370f06
-- title:
--   T: k Finite Module irreducible of irreducible unitary Rep
-- statement:
--   The T construction uses the k Finite Module irreducible of irreducible unitary Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFiniteModuleIrreducibleOfIrreducibleUnitaryRepStatement.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KFiniteModuleIrreducibleOfIrreducibleUnitaryRepStatement.lean#L14-L15

import Mathlib
import Definitions.hex_d3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFiniteModuleIrreducibleOfIrreducibleUnitaryRep
import Definitions.hex_f7.hex_db.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKMultOneP
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Definitions.hex_9f.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFiniteModuleIrreducibleOfIrreducibleUnitaryRepStatement
import Theorems.hex_73.hex_65.Thm_Formalism_FourierDecayAlt_P_A6x8_Adic_root
import Theorems.hex_59.hex_fc.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Adic_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.HolDS
open Formalism.REAL (GlRel IsUnitary IsWeight KHighest root Jm inG)
open Formalism.QuantumDeterminants (lowK IsHCParam)
open Formalism.MainNotions.S (IsURepOn IsIrredOn UJset IsKFin IsKTypeOf IsKStableOn IsDS lowKSub vNormSq)
open CompanionTheory.D.DSIC (KRel KUnit KStab IsSmMod)
open CompanionTheory.D.LK (IsKMod IsMin)
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kFiniteModule_irreducible_of_irreducible_unitaryRep : ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (D : Submodule ℂ H) (E : Fin n → Fin n → Module.End ℂ D), CompleteSpace H → IsURepOn (UJset ε) σ → IsIrredOn (UJset ε) σ → IsKMod ε σ D E → ∀ N : Submodule ℂ D, (∀ a b, ∀ x ∈ N, E a b x ∈ N) → N = ⊥ ∨ N = ⊤ := by sorry
