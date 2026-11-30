-- Prove2me | Theorems.hex_f2.hex_50.Thm_Parikh_insertion_enabled
-- name    : Parikh.insertion_enabled
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T09:49:07.618458+00:00
-- url     : https://prove2.me/theorems/f2503bcd-0399-44d8-bbb0-532a364d8d29
-- title:
--   Parikh: insertion enabled
-- statement:
--   Support means an internal occurrence, including an empty-production node (`lem:enabled`).
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/Parikh/Decomposition.lean#L84-L100
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/Parikh/Decomposition.lean#L84-L100

module
public import Definitions.hex_a9.hex_51.Def_LeanPool_Parikh_GrammarTrees
public import Definitions.hex_53.hex_b8.Def_LeanPool_Parikh_BoundedCutSupport
public import Definitions.hex_6d.hex_51.Def_LeanPool_Parikh_ParseTreePaths
public import Definitions.hex_82.hex_91.Def_LeanPool_Parikh_TreePlugging
public import Definitions.hex_89.hex_3f.Def_LeanPool_Parikh_TreeReplacement
public import Mathlib.Algebra.Order.Group.Nat
public import Definitions.hex_80.hex_b3.Def_LeanPool_Parikh_Decomposition
set_option autoImplicit true
@[expose] public section
public section
open Parikh
variable {T : Type*}

theorem Parikh.insertion_enabled (g : ContextFreeGrammar T) (t C : ParseTree T g.NT)
    (A : g.NT) (ht : Complete g t) (hC : Cycle g C A) :
    (∃ t', Inserts g t C t') ↔ A ∈ t.support := by sorry
