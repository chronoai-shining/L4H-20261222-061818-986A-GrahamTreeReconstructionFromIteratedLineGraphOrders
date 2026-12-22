# Do the vertex counts of iterated line graphs determine a tree?

## Original statement

Let $T$ and $U$ be finite trees. Write $L^0(G)=G$ and $L^{k+1}(G)=L(L^k(G))$ for the iterated line graphs. If $|V(L^k(T))|=|V(L^k(U))|$ for every integer $k\ge 0$, must $T$ and $U$ be isomorphic?

## Source or original work

Open Problem Garden credits Ronald L. Graham. Cooper, Kay and Swifton state the conjecture explicitly and give a lower bound for the number of distinct sequences. The encoding follows the open statement by @ishaanzee.

## Definitions and assumptions

Graphs are simple and undirected. A tree is nonempty, connected and acyclic. The vertices of $L(G)$ are the edges of $G$. Two distinct such vertices are adjacent exactly when the corresponding edges share an endpoint. If there are no edges the next graph has no vertices. The sequence includes all subsequent zeros.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Graham's conjecture on tree reconstruction

https://www.openproblemgarden.org/op/grahams_conjecture_on_tree_reconstruction

Paper 6b2875c300602689732f4b95 / 3 / root

SHA-256: 2eec8297a8863064a98d7da2accff07c94d5721f3a94a0761823be520557b0ca

Open Problem Garden 164, Problem, second sentence and sequence of vertex counts

Problem for every graph $ G $, we let $ L(G) $ denote the line graph of $ G $. Given that $ G $ is a tree, can we determine it from the integer sequence $ |V(G)|, |V(L(G))|, |V(L(L(G)))|, \ldots $?
