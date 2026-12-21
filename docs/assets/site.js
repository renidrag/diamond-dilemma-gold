"use strict";
(() => {
  const contents = [...document.querySelectorAll("aside ol a")];
  const sections = contents.map(a => document.getElementById(a.hash.slice(1)));
  function indicate(links, active) {
    for (const a of links) {
      if (a === active) a.setAttribute("aria-current", "location");
      else a.removeAttribute("aria-current");
    }
  }
  let previous = -2;
  function markChapter() {
    const threshold = window.innerHeight * .24;
    let current = -1;
    for (const [i, section] of sections.entries()) {
      if (section.getBoundingClientRect().top <= threshold) current = i;
    }
    if (window.innerHeight + scrollY >= document.documentElement.scrollHeight - 2) current = sections.length-1;
    if (current === previous) return;
    previous = current;
    indicate(contents, contents[current]);
  }
  addEventListener("scroll", markChapter, {passive: true});
  addEventListener("resize", markChapter);
  markChapter();
})();
