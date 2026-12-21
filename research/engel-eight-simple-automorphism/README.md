# A simple-group criterion for a left 3-Engel involution

Lean verifies the sufficiency direction of the simple-quotient reduction for Traustason’s question. Suppose an infinite finitely generated simple group $S$ has exponent eight and has a nonidentity automorphism $\alpha$ with $\alpha^2=1$ such that

$$
(s^{-1}\alpha(s))^4=(s\alpha(s))^4=1 \qquad (s\in S).
$$

The semidirect product by the order-two action then has exponent eight. Its marked involution is left 3-Engel, and its normal closure contains $S$, so that closure fails local finiteness. This is the conditional theorem `EngelEight.simple_automorphism_suffices`. The existence of $S$ and $\alpha$ and the necessity direction remain open in this formalization. [Kourovka problem 20.107](https://arxiv.org/html/1401.0300v52#p691.1) · [AlyciaBHZ’s written simple-quotient reduction](https://github.com/lean4human/L4H-20261217-161948-3FB2-LeftThreeEngelInvolutionExponentEight/issues/2#issuecomment-7875656734)

## Replay

From the topic checkout, use Lean 4.35.0 and a built Mathlib environment at commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Run the following, setting `mathlib_env` to the absolute path of that Lake workspace.

```sh
scratch=$(mktemp -d)
target=lean/targets/proposition/Target.lean
criterion=research/engel-eight-simple-automorphism/SemidirectCriterion.lean
pinned=cb86210caf8459c3403be49606123f28c6cd53c818ffa6708bfcac96cefb4b39
test "$(shasum -a 256 "$target" | cut -d ' ' -f 1)" = "$pinned" || exit 1
cp "$target" "$criterion" "$scratch/"
(
  cd "$mathlib_env" || exit 1
  lake env sh -ec '
    cd "$1"
    export LEAN_PATH="$1:${LEAN_PATH:-}"
    lean --trust=0 -DwarningAsError=true -o Target.olean Target.lean
    lean --trust=0 -DwarningAsError=true SemidirectCriterion.lean
  ' sh "$scratch"
)
```

The two-coset identity uses propositional extensionality and quotient soundness. The conditional counterexample theorem also uses classical choice.

Original formalization under CC BY 4.0.
