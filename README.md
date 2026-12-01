# Verified Functional Data Structures: Priority Queues in LiquidHaskell

Master's thesis, RPTU Kaiserslautern-Landau, 2025.
Examiners: Prof. Dr. Ralf Hinze and Michael Youssef, M.Sc.

📄 **[Read the thesis (PDF)](thesis/thesis.pdf)** · 🎞️ **[Defense slides](https://m3hransh.github.io/thesis-presentation/)**

This project verifies two purely functional priority queues, a **leftist heap**
and a **binomial heap**, with [LiquidHaskell](https://ucsd-progsys.github.io/liquidhaskell/).
LiquidHaskell adds refinement types to Haskell and checks them with an SMT
solver, so correctness properties are proved when the code compiles, with no
separate proof assistant and no rewritten model of the code.

## What is verified

Both heaps implement one interface
([`PriorityQueue.Base`](code/src/PriorityQueue/Base.hs)): `empty`, `isEmpty`,
`insert`, `merge`, `findMin` and `splitMin`.

**Leftist heap** ([`LeftistHeap.hs`](code/src/PriorityQueue/LeftistHeap.hs))
- All operations are fully verified.
- **Heap order:** every node is a lower bound of its subtrees.
- **Leftist property and rank correctness.**
- **No elements lost or invented:** the multiset (bag) of elements is preserved.
  For example, `merge` returns exactly the union of its inputs, and `splitMin`
  returns the true minimum plus a heap holding all the other elements.
- Termination of `merge` is proved with an explicit metric.

**Binomial heap** ([`BinomialHeap.hs`](code/src/PriorityQueue/BinomialHeap.hs))
- Verified in three layers:
  - perfect binary trees with left-ordering (`BinTree`)
  - pennants with minimum roots (`Pennant`)
  - rank-consistent bit-lists (`BinomialHeap`)
- Verified bit-level arithmetic for insertion and merge (`bSum`, `bCarry`, `bAdd`).
- Verified tree dismantling, heap reversal, and the full `splitMin` with its
  supporting lemmas.

Example of a specification from the leftist heap: `merge` keeps the heap order
and the exact contents of both inputs.

```haskell
{-@ heapMerge :: h1 : LeftistHeap a
              -> h2 : LeftistHeap a
              -> { h : LeftistHeap a | HeapMergeMin h1 h2 h && BagUnion h1 h2 h }
              / [size h1, size h2, 0]
@-}
```

The proofs use reflection, measures, proof by logical evaluation (PLE) and
termination metrics. Chapter 6 of the thesis covers the results, along with
LiquidHaskell's strengths and limitations.

## Repository layout

| Path            | Contents                                            |
| --------------- | --------------------------------------------------- |
| `code/`         | Haskell library and tests (Stack / Cabal project)   |
| `thesis/`       | LaTeX source and the compiled [thesis.pdf](thesis/thesis.pdf) |
| `presentation/` | Slidev slides for the thesis defense ([live](https://m3hransh.github.io/thesis-presentation/)) |

## Running the verification

LiquidHaskell runs as a GHC plugin, so **building the library is what checks
the proofs**. A failed refinement shows up as a compile error.

With [Nix](https://nixos.org/download/) and flakes enabled:

```sh
cd code
nix develop      # provides GHC, Stack, Cabal and the Z3 SMT solver
stack build      # compiles and verifies the library
stack test       # runs the unit tests
```

Without Nix, install Stack and [Z3](https://github.com/Z3Prover/z3) yourself,
then run the same `stack` commands. `stack.yaml` pins LiquidHaskell to a specific
commit.

To build the thesis PDF, run `nix develop` in `thesis/`.

## References

- [LiquidHaskell documentation](https://ucsd-progsys.github.io/liquidhaskell/)
- [LiquidHaskell lectures by Niki Vazou](https://nikivazou.github.io/lh-course/Lecture_01_RefinementTypes.html)

## License

MIT. See [LICENSE](LICENSE).
