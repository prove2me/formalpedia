-- Prove2me | Theorems.hex_f2.hex_04.Thm_Eden_torus_subset_attractor
-- name    : Eden.torus_subset_attractor
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T13:08:34.547795+00:00
-- url     : https://prove2.me/theorems/f2041ae4-5e62-4853-b05a-268d6978d9c7
-- title:
--   Eden: torus subset attractor
-- statement:
--   The Eden construction uses the torus subset attractor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/InvariantSets.lean#L56-L58
-- source:
--   https://github.com/MColbrook/Eden_conjecture/blob/9e803e9885d23064a24b138b0068a249f97d13ed/Eden/InvariantSets.lean#L56-L58

import Definitions.hex_51.hex_0c.Def_Eden_RadialDynamics
import Definitions.hex_b3.hex_52.Def_Eden_Evolution
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Definitions.hex_df.hex_a5.Def_Eden_InvariantSets
set_option autoImplicit true
noncomputable section
open Eden

theorem Eden.torus_subset_attractor : torus ⊆ attractor := by sorry
