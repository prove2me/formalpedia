-- Prove2me | Theorems.hex_e2.hex_6b.Thm_UpperTheory_V_Sd_S2_emb
-- name    : UpperTheory.V.Sd.S2.emb
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:32:36.100059+00:00
-- url     : https://prove2.me/theorems/e26b2009-9841-472a-a7c2-0005f24f2f2a
-- title:
--   S2: emb
-- statement:
--   The S2 construction uses the emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/QuadraticSplitting/Imports.lean#L5-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/QuadraticSplitting/Imports.lean#L5-L8

import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_57.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_QuadraticSplitting_Imports
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual UpperTheory.V.Base

theorem UpperTheory.V.Sd.S2.emb (k F Ω : Type) [Field k] [NumberField k] [Field F] [NumberField F] [Field Ω] [Algebra k F] [Algebra k Ω]
    [Algebra F Ω] [IsScalarTower k F Ω] [IsAlgClosure k Ω] : Topology.IsEmbedding (galEmb k F Ω) := by sorry
