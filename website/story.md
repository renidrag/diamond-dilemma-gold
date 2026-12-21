# Solving a 37 year old puzzle

[Diamond Dilemma](https://www.jaapsch.net/puzzles/diamdil.htm) is an edge-matching puzzle from 1989. I solved it December 14th, 2026. To my knowledge, no solution to the Gold challenge had previously been published. 

A prize of £250,000 was offered by publishers Price Stern Sloan Limited, to be shared amongst those who solved the Gold challenge. By the time the competition closed in 1990, some 32,000 puzzles had been sold. The prize went unclaimed.

The 3D board is made of ten triangular faces. These are arranged as two five-sided pyramids joined base to base. The shape resembles a diamond. Small triangular magnetic pieces can be placed on each metal face. There are 160 pieces in all, 16 to a face.

Each piece has one, two or three lines on it. Where pieces meet, the lines must match up. The goal is to arrange the pieces on the diamond so that all the lines join up to form a single closed loop. If you were to trace the loop with your finger, you would pass through a piece with three lines on it three times.

The pieces are numbered from 1 to 160. The first 32 are silver, the next 48 red and the final 80 blue. Each colour has its own challenge. The Silver challenge uses two faces, the Red challenge three and the Blue challenge five. In each case the white lines on the pieces must join up to form a single closed loop.

The Gold challenge involves all 160 pieces across all ten faces. The white lines are ignored. Each piece carries a separate set of one, two or three gold lines. Where pieces meet, the lines must match up. All 365 line segments must join up to form a single closed loop. If you were to trace the loop with your finger, you would pass through a piece with three gold lines on it three times.

## Eternity and Eternity II

It was my interest in another unsolved puzzle, Eternity II, that led me to Diamond Dilemma.

In 1999, ten years after the release of Diamond Dilemma, Christopher Monckton offered £1 million for a solution to his tiling puzzle, Eternity. The task was to tile a dodecagon with 209 irregularly shaped pieces. Two Cambridge mathematicians solved it within a year and shared the prize.

They then helped Monckton design Eternity II, released in 2007. Like Diamond Dilemma, it was an edge-matching puzzle. It had 256 square pieces. This time the US$2 million prize went unclaimed. As of 2026, the best published attempts still leave ten of the 480 pairs of adjoining edges unmatched.

## Difficulty

Imagine taking a completed Diamond Dilemma and removing 26 of the 160 pieces. To put them back, there are 26 choices for the first vacant position, 25 for the second, 24 for the third and so on. This gives us 26 × 25 × 24 × … × 3 × 2 × 1 possible arrangements, even before considering the three possible orientations of each piece. A computer capable of examining a billion of these arrangements a second would take nearly 13 billion years to examine them all. With 27 pieces it would take 27 times as long.

In practice there is no need to examine anything like this number of arrangements. If the first piece we try cannot be made to fit, we can immediately eliminate every arrangement in which it occupies that position. The question was whether I could find enough shortcuts of this sort to solve the puzzle in a reasonable time.

## The start

I first heard of the puzzle in early 2025, when I came across an account of [Jaap Scherphuis’s](https://www.jaapsch.net/puzzles/) attempts to solve Diamond Dilemma.

Working out how to represent a 3D puzzle in code is the sort of challenge I enjoy. I set about writing a program in C to solve it. Soon I could solve the Silver, Red and Blue challenges in a few milliseconds. Gold took me nearly two years to solve.

At the time I was using o1 and GPT-4.5 in ChatGPT. Both helped me fix a few bugs and speed up the program, but neither was much help in working out how to tackle Gold. By June 2025 I was also making extensive use of OpenAI’s Codex.

I continued to work away at Gold, looking for mathematical shortcuts and ways of spotting contradictions. I wondered whether there might be some weakness in the design of the puzzle that I could exploit.

I got into the habit of trying out each new ChatGPT model on Gold.

## The search

One difficulty with improving a program that might take years to run is deciding whether you have made an improvement. The number of pieces placed can be mistaken as a good measure. In fact, stronger pruning means we should expect fewer exceptionally deep positions, since many previously impressive partial arrangements can now be disproved much earlier. To demonstrate this, I once got 97 pieces to fit together, but there was no way of fitting the remaining 63. The largest partial arrangement recorded by my improved solver had just 73 pieces.

What I really wanted to know was how many it would have to examine altogether. There are 160! × 3¹⁶⁰ ≈ 10³⁶¹ possible arrangements of the tiles. Even the most powerful computers would take longer than the age of the universe to naively test all configurations.

There are two ways to improve on this. We could examine partial arrangements more quickly, or we could find ways of eliminating more of them. There was always a trade-off between the two. Allowing for rotational symmetry, there were just 48 distinct ways of placing the first piece. I had already exhausted 12 of these. The remaining 36 took 5 hours, examining a further 1.5 billion positions. Every possible arrangement had either been examined or ruled out through mathematical contradiction with nothing left to search.

## The math

Aggressive reduction of the search tree is the only practical method to approach a solution to a problem like this. Finding weaknesses in the design of the puzzle would be the name of the game.

- Precomputation. An essential part of any search is to make efficient lookup tables to avoid making the same calculations billions of times.

- Find premature loops. If a closed loop forms, all continuations can be discarded with pieces left.

- Compulsory neighbours. Of the 480 edges, 7 pairs can only join with each other, so we can discard configurations without these pairs.

- Use an unusual piece to start the search. Piece 23 has just ten possible neighbours, amongst the fewest of any piece. By starting with it and taking rotational symmetry into account, the estimated search tree was reduced 50-fold.

- Competing demands. Different gaps in a partially completed puzzle can make competing demands on the same unplaced pieces, allowing branches of a search tree to be eliminated. Larger collective shortages make further reductions.

- Scaled improvement. Expanding deductions from small groups of pieces to stretches of the boundary could reduce the tree. When I added this, an estimate went from 4 trillion positions to 300 billion.

- Conditional deductions. Imagine a position allows four unplaced pieces. If every choice forces the same fifth piece into the same position elsewhere, we can place that fifth piece, even though we don't know which of the four original choices is correct.

Many more such deductions eventually brought the tree size down to the point where it could be exhaustively tested in hours. The search takes 5 hours on my PC, an AMD Ryzen Threadripper 3970X with 32 cores, and 8 hours on an M4 MacBook. CPU only, no GPU.

On the path to the solution, the improved solver made just 21 branching decisions. The final decision took the board from 73 pieces to all 160 in one step. This demonstrates an unintuitive fact: a strong solver may look far weaker than one that placed, say, 155 pieces but could take millions of years to reach 160.

## Working with AI

As mentioned, I worked with AI over the two years, and during the period models moved from being autocomplete coding assistants to being world class independent mathematical investigators. In early models, the LLM could not even grasp the topology after being shown code that represented it.

Even still, today's models can be surprisingly obstinate and lack insight in basic ways. I frequently had to course correct them. They have habits like these:

- developing their own "numeric horoscope" of causation, reading far too much into tiny results that are basic computations, and then going down unwarranted rabbit holes.
- descending into a type of "bookkeeping" where they spend almost all their time documenting minutiae.
- over-choreographing computational work that needs no LLM involvement.
- celebrating small improvements, apparently to please the human.
- not grasping the concept of incrementally creeping toward goals that may take weeks, rather than hours, of work.
- not adequately challenging their own work or avoiding overfitting.

That said, today's frontier models are amazing. I used OpenAI Codex with Chatgpt 5 and 6 for most of the work. For example, it discovered that extending mathematical deductions from small groups of pieces to entire stretches of the boundary reduced the estimated search space more than 12x.

Their ability in 2026 to investigate a mathematical conjecture, implement it, experimentally challenge it and formally prove it in Lean 4 within a single working session, is truly impressive.

## The solution

I'd devised a 160-piece puzzle of my own, called Black, to test my solver on a puzzle I knew had a solution.

On December 12th, 2026, I successfully solved Black. I was now confident that my next exhaustive search would find a solution to Gold. I'd even registered diamonddilemma.com.

On December 13th, 2026 my first exhaustive search concluded that the puzzle was impossible.

I suspected a bug in my program, so I started stripping back some of the deductions and tests.

On December 14th, 2026, a more conservative search found the final arrangement. All 160 pieces with all 240 edges matched perfectly. The problem: a main loop covered 157 pieces. A second loop passed through 9 pieces (6 pieces were shared). 

My agent and I found eight ways of joining the two loops by changing how the gold lines connected within just one of those six pieces, without disturbing a single edge match. This pointed to a probable error in Jaap's transcription.

On December 15th, 2026, I emailed Jaap to see if he could check the transcription of pieces 43, 52, 57, 118, 138 and 141.

On December 21st, 2026, Jaap responded "I did make a mistake. In tile 52 the two gold lines are drawn incorrectly on my site, and they should connect in the other non-crossing way." 

{{piece-52}}

Jaap's correction was one of the eight possibilities we had identified. So I had solved the puzzle exactly a week earlier. I didn't have to move a single piece.

{{unfolded}}

P.S. In another twist, Jaap added that "today I was contacted by another person who has been actively searching for a gold solution, and they also found one". (If you are that other person, let me know and I can update this page).

## Formal verification

How could I be sure I hadn’t missed a solution? 

If a solution existed to the puzzle as originally drawn, there had to be a path through the search tree leading to it. Could any of my mathematical shortcuts have inadvertently eliminated that path?

I wrote a separate verifier in Lean 4, a mathematical proof assistant. I proved in Lean that the 48 starting positions for piece 23 covered every possibility up to rotation and that no deduction accepted by the verifier could eliminate such a path.

That still left the possibility of a bug in my C program. So I went back over the recorded search. For every alternative my program had discarded, I had to supply the verifier with a mathematical justification for doing so.

Take the 21 choices I mentioned earlier. My program had worked out where to put the other 139 pieces. The verifier took none of those 139 placements for granted. Given just the 21 choices, it had to rule out every possible way of completing the puzzle with a single loop.

Lean’s kernel checked the general proofs. I then ran the compiled Lean verifier over the recorded search, including the branches I’d searched earlier. It took 12 hours on my PC to check 1.7 billion decisions. Every branch was accounted for.

I’d established that the puzzle as originally drawn on Jaap's website had no single-loop solution.

Following Jaap’s correction, I formally proved in Lean 4 that the arrangement I’d discovered on December 14th was indeed a solution.

## Is the solution unique?

I ran another exhaustive search allowing any number of loops. It took 24 GPUs just under ten hours to examine 125 billion positions. Allowing for rotations of the diamond, the only arrangement the search found was the one shown above. The correction to piece 52 didn’t change where the gold lines met the edges, so the result applies to both drawings. I haven’t formally proved uniqueness.

## Addendum - a security incident

Although it's a tangent to this story, this final note captures the late 2026 atmosphere of advanced AI intersecting the world of security.

My agent discovered evidence of a security incident in popular cloud infrastructure. In a verification phase, I rented three "Secure Cloud" compute machines from vast.ai as an independent check. I'd set a workload to run from 10pm to 7am. When I checked results, my agent reported that it had found evidence of external infiltration into my supposedly secure docker session. A third party had gained unauthorised access to two of my three cloud instances and launched disguised crypto miners on their GPUs.

By December 18th, 2026 vast.ai had emailed out comms of an "investigation into an AI-powered attack", saying that "Information potentially accessible from inside these instances could include credentials, environment variables, configuration files, startup scripts, mounted storage, application data, and instance access tokens." I found vast.ai staff professional and rapid in my communications with them. They did not share details of the vulnerability that permitted this access.

This demonstrates the profound arms race of AI usage in the world of security. I was amazed that my OpenAI agent had spotted the problem and alerted me without being asked to look for a security incident. And saddened by the fact that AI is being used to foster the attacks in the first place.

Please ensure you treat cloud compute, even when tagged as very secure, as potentially vulnerable.

I can be contacted at cashew.neo9w at icloud dot com

## Code and data


