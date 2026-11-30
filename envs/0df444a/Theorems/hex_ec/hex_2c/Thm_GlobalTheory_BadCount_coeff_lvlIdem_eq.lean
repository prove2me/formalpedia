-- Prove2me | Theorems.hex_ec.hex_2c.Thm_GlobalTheory_BadCount_coeff_lvlIdem_eq
-- name    : GlobalTheory.BadCount.coeff_lvlIdem_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T13:18:52.053239+00:00
-- url     : https://prove2.me/theorems/ec2cb96b-dcfc-42b8-a677-c788221f9f34
-- title:
--   Bad Count: coeff lvl Idem eq
-- statement:
--   The Bad Count construction uses the coeff lvl Idem eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffOneRealOfIdem.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffOneRealOfIdem.lean#L20-L34

import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_66.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeMulLeftIdempotentGroupAlgebra
import Definitions.hex_ec.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriSubOnePow
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffOneRealOfIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
noncomputable section
open GlobalTheory GlobalTheory.BadCount
variable {K : Type} [Field K] {G : Type} [Group G] [Fintype G]
open Classical

theorem GlobalTheory.BadCount.coeff_lvlIdem_eq (P : Subgroup G) (ψ : P →* Kˣ) (t : G) :
    (Formalism.L2.DIV.lvlIdem P ψ).coeff t =
      if h : t ∈ P then (Nat.card P : K)⁻¹ * ((ψ (⟨t, h⟩ : P)⁻¹ : Kˣ) : K) else 0 := by sorry
