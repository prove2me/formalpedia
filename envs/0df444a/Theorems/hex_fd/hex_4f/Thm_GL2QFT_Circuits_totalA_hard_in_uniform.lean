-- Prove2me | Theorems.hex_fd.hex_4f.Thm_GL2QFT_Circuits_totalA_hard_in_uniform
-- name    : GL2QFT.Circuits.totalA_hard_in_uniform
-- status  : Proved
-- author  : @dmitry
-- created : 2026-11-29T19:59:15.878136+00:00
-- url     : https://prove2.me/theorems/fd4f117e-34bf-54d2-b168-4778fd1173f5
-- title:
--   Uniform reversible input routing for the hard block of totalA
-- statement:
--   For $q > 2$, there is a uniform polynomial-size reversible Clifford+T circuit implementing the injective routing permutation from the hard input register $\mathrm{InRegHard}(D)$ (encoded by $\mathrm{inCodeA}_D$) to `D.gammaInCode` extracting $(\gamma, c)$ with $c \in \mathrm{Option}\,\mathrm{Lab}$.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko, Ozols (2026), Quantum Fourier transform toolbox, arXiv:2608.28573, Theorem 6.13 / Lemma 6.23

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

open Classical
open GL2QFT GL2QFT.Supplement GL2QFT.Supplement.TotalA GL2QFT.Supplement.AGammaGates QAlgorithms QAlgorithms.Complexity

namespace GL2QFT
namespace Circuits

theorem totalA_hard_in_uniform :
    UniformlyImplementsOn (fun D => 2 < D.q)
      (fun D (x : InRegHard D) => inCodeA D x.1)
      (fun D => D.gammaInCode)
      (fun D => permMat fun x : InRegHard D =>
        match x.1.1.1 with
        | .inr γ => (γ, if x.1.1.2.2.1 then (match x.1.1.2.1 with | .inl ab => some ab.1 | .inr _ => none) else none)
        | .inl _ => (0, none)) := by sorry

end Circuits
end GL2QFT
