# Mvt

A formally verified proof of the Mean Value Theorem (MVT) using Lean 4.

The proof chain is as follows: Bolzano-Weierstrass (assumed) -> Extreme Value Theorem -> Rolle's Theorem -> MVT. The Bolzano-Weierstrass theorem was chosen as the groundwork to the hand-crafted proofs since it is equivalent to the completeness of the real numbers, a statement that is axiomatic in the context of the reals. The extreme value theorem proof utilises BW but in conjuction with careful sequence construction and a contradiction argument, hence assuming BW but not the EVT seemed like a good standard of rigour for the scope of this project.

The EVT was split into its maximising and minimising versions to be used cleanly in the two respective cases of the Rolle's theorem proof. The maximising version was produced first, and was used directly to prove the minimising version rather than writing both from scratch and repeating logic.

A classic corollary of the MVT is also provided as an example of a use-case for the theorem.

Additionally, a formalised proof of the irrationality of sqrt(2) is included which was used as an introductory exercise before proving the MVT.