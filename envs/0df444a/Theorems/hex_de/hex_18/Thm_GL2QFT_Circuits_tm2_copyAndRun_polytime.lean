-- Prove2me | Theorems.hex_de.hex_18.Thm_GL2QFT_Circuits_tm2_copyAndRun_polytime
-- name    : GL2QFT.Circuits.tm2_copyAndRun_polytime
-- status  : Proved
-- author  : @dmitry
-- created : 2026-11-29T18:20:52.643297+00:00
-- url     : https://prove2.me/theorems/de180907-1332-5a3f-872a-24a3520a07f5
-- title:
--   Polynomial-time copy-and-run wrapper for TM2 string functions
-- statement:
--   If $f : \{0,1\}^* \to \{0,1\}^*$ is computable in polynomial time by a TM2 machine, then so is the self-delimiting copy-and-run map $x \mapsto \mathrm{quote}(x) \mathbin{\|}\! 0 \mathbin{\|} f(x)$.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Lemma 6.8

import Definitions.hex_37.hex_1b.Def_GL2QFT_Circuits_Combinators

open Classical
open QAlgorithms QAlgorithms.Complexity

namespace GL2QFT
namespace Circuits

theorem tm2_copyAndRun_polytime {f : Str → Str} (hf : PolyTimeComputable f) :
    PolyTimeComputable (fun xs : Str => (xs.flatMap fun b => [true, b]) ++ [false] ++ f xs) := by sorry

end Circuits
end GL2QFT
