-- Prove2me | Theorems.hex_e1.hex_0d.Thm_ConLecheBridge_equinumerous_of_card_eq
-- name    : ConLecheBridge.equinumerous_of_card_eq
-- status  : Proved
-- author  : @LG
-- created : 2026-11-29T02:41:51.752207+00:00
-- url     : https://prove2.me/theorems/e10dbae4-9fec-5ded-9eed-e6b6dd60ba0f
-- title:
--   Equal cardinality gives ConLeche's meta-level equinumerosity
-- statement:
--   **Equal cardinality gives ConLeche's meta-level equinumerosity.** The connective tissue between Mathlib's cardinals and ConLeche's Tarski-form clause. ConLeche's `Equinumerous mem y u` asks for a *meta-level* function `V → V` restricting to a bijection from the members of `y` onto the members of `u` ("some (meta-level) function restricts to a bijection", `ConLeche/SetTheory/Core.lean`) — not for a set-level bijection inside the model. Mathlib's `Cardinal.eq` says equal cardinals admit some bijection between *small* types; on the `ZFSet` side, `card y = #(Shrink y)`, and the equal-cardinality bijection lives between the shrunk types, so it must be transported back to a global function on `ZFSet` that is defined even outside `y` (ConLeche's function has no domain restriction — it is `V → V`).
--
--   Formalized: $\mathrm{card}\ y = \mathrm{card}\ s$ implies `ConLeche.Equinumerous (· ∈ ·) y s`.
--
--   **Proof sketch.** From `Cardinal.eq` obtain a bijection $e' : \mathrm{Shrink}\ y \simeq \mathrm{Shrink}\ s$; compose $e := (\mathrm{equivShrink}\ y).trans\ (e'.trans\ (\mathrm{equivShrink}\ s)^{-1}) : y \simeq s$. Define the global function classically ("`classical`"): $f\ z = $ if $hz : z \in y$ then $(e \langle z, hz\rangle).1$ else $z$ — a total `ZFSet → ZFSet` function, arbitrary (the identity) outside $y$, where ConLeche's clause never inspects it. Then verify the three conjuncts: ($\to$) members of $y$ map into $s$; (injectivity) two members of $y$ with $f\ z = f\ z'$ have $e \langle z,{-}\rangle = e \langle z',{-}\rangle$, hence $z = z'$ by injectivity of $e$ (`Subtype.ext`); (surjectivity) every member $w$ of $s$ is $f z$ for $z = (e^{-1} \langle w,{-}\rangle).1 \in y$ (`Equiv.apply_symm_apply`, `Subtype.coe_eta`). This is where the equivalence "a set-level bijection yields a meta-level one by choice" (core docstring) is realized.
-- source:
--   blob/4d3983423b57b7aa127118e1677517e5b40b959e/bridge/lean4lean-model/ConLecheBridge/Carneiro.lean#L117-L137

import Mathlib
import Definitions.hex_43.hex_e7.Def_conleche_set_theory
import Definitions.hex_45.hex_37.Def_omega_inaccessibles

namespace ConLecheBridge

universe u

open Cardinal Order ZFSet

theorem equinumerous_of_card_eq {y s : ZFSet.{u}} (h : card y = card s) :
    ConLeche.Equinumerous (· ∈ ·) y s := by sorry

end ConLecheBridge
